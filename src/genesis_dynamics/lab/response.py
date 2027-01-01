"""Perturbations are interventions on one matched, replayable history."""

import os
import sys
from functools import lru_cache
from itertools import product

import numpy as np

from .architecture import clock_seed
from .clock_trials import locate
from .encounters import board
from .kernel import ROOT
from .runtime import digest, require, winding


def shrink_ray(y, dy, tau):
    return np.where(
        (abs(y) > tau)
        | ((y == tau) & (dy > 0))
        | ((y == -tau) & (dy < 0))
        | (tau == 0),
        dy,
        0.0,
    )


def tangent(st, z, w):
    """One-sided directional derivative, including absolute-load kinks at zero."""
    p = np.ones(st.n_edges)
    dp = np.zeros_like(p)
    for j in (st.j0, st.j1, st.j2):
        x = np.where(j >= 0, z.ravel()[j], 1)
        h = np.where(j >= 0, w.ravel()[j], 0)
        dp = dp * x + p * h
        p *= x

    def total(a):
        return np.bincount(st.edge_tgt, weights=a, minlength=z.size)

    s = total(st.sm_f64 * p)
    d = total(st.m_f64 * abs(p))
    ds = total(st.sm_f64 * dp)
    dd = total(st.m_f64 * np.where(p == 0, abs(dp), np.sign(p) * dp))
    den = st.g_l / st.g + d
    y = s / den
    return shrink_ray(y, (ds - y * dd) / den, st.tau).reshape(z.shape)


def state(heading, phase):
    z = clock_seed(heading)
    for _ in range(phase):
        z = z[..., [1, 0]] * [-1, 1]
    return z


def displacement(frame):
    a = locate(frame)
    if a is None:
        return None
    return {
        "corner": a[0],
        "winding": winding(a[1]),
        "phase": float(np.arctan2(a[1][0, 1], a[1][0, 0])),
    }


@lru_cache(8)
def mute(target):
    from .kernel import law
    from .worlds import audit

    csr, _ = board(False, 12)
    rows = list(csr.incoming_terms_exact())
    rows[target] = []
    return audit(law.GeneralHypergraphSpec.from_incoming(len(rows), rows))


def probe(
    heading=0,
    phase=0,
    xy=(5, 7),
    channel=0,
    amplitude=1e-7,
    duration=1,
    mode="kick",
    steps=48,
    onset=0,
):
    require(
        mode in ("kick", "port", "edit", "mute")
        and 0 <= onset
        and 0 < duration <= steps - onset <= 4096
        and np.isfinite(amplitude),
        "intervention",
    )
    require(
        0 <= heading <= 4
        and phase in range(4)
        and len(xy) == 2
        and all(0 <= i < 12 for i in xy)
        and channel in (0, 1),
        "coordinate",
    )
    csr, st = board(False, 12)
    z = state(heading, phase)
    ctrl = z.copy()
    target = (*xy, channel)
    w = np.zeros_like(z)
    w[target] = amplitude
    if mode == "mute":
        cut, muted = mute(np.ravel_multi_index(target, z.shape))
    previous = np.array([displacement(z)["corner"]] * 2)
    travel = np.zeros_like(previous)
    tracks = []
    masks = []
    errors = []
    shifts = []
    phase_errors = []
    for i in range(steps):
        port = None
        active = st
        if onset <= i < onset + duration:
            if mode == "kick":
                z = z + w
            if mode == "edit":
                z[target] = amplitude
            if mode == "port":
                port = w.ravel()
            if mode == "mute":
                active = muted
        require(abs(z).max() <= 1, "kick exceeds domain")
        ctrl = st.step(ctrl.ravel()).reshape(z.shape)
        z = active.step(z.ravel(), port).reshape(z.shape)
        errors.append(float(abs(z - ctrl).max()))
        p, q = displacement(z), displacement(ctrl)
        masks.append(int(np.count_nonzero((z != 0) != (ctrl != 0))))
        if p and previous is not None:
            now = np.array([p["corner"], q["corner"]])
            delta = (now - previous + 6) % 12 - 6
            if abs(delta).max() <= 1:
                travel += delta
                previous = now
            else:
                previous = None
        else:
            previous = None
        tracks.append(None if previous is None else travel.tolist())
        shifts.append(None if previous is None else (travel[0] - travel[1]).tolist())
        phase_errors.append(
            None if not p else float(np.angle(np.exp(1j * (p["phase"] - q["phase"]))))
        )
    return {
        "heading": heading,
        "phase": phase,
        "site": list(xy),
        "channel": channel,
        "amplitude": amplitude if mode != "mute" else None,
        "duration": duration,
        "mode": mode,
        "ticks": steps,
        "onset": onset,
        "support_xor": masks,
        "unwrapped": tracks,
        "post_release_shift_change": None
        if shifts[-1] is None
        else np.subtract(shifts[-1], shifts[onset + duration - 1]).tolist(),
        "csr": csr.csr_sha256,
        "muted_csr": cut.csr_sha256 if mode == "mute" else None,
        "error": errors,
        "shift": shifts,
        "angle_delta": phase_errors,
        "final": digest(z),
        "reference": digest(ctrl),
        "last": displacement(z),
    }


def verify():
    os.environ["ATLAS_NO_ORGANISM"] = "1"
    sys.path.insert(0, str(ROOT))
    from theia_dynamics.schema import csr_to_exact_incoming
    from theia_dynamics.steering_calculus import step_with_jacobian_f64

    from .fidelity import contact
    from .inventory import PILOT

    sys.path.insert(0, str(PILOT))
    csr, st = board(False, 12)
    samples = []
    for h, k in product((0, 1), range(4)):
        z = state(h, k)
        clean = st.step(z.ravel()).reshape(z.shape)
        # Local chart away from seam, squared-amplitude center.
        pos = np.indices(z.shape[:2])
        mass = (clean**2).sum()
        mu = (pos * (clean**2).sum(2)).sum((1, 2)) / mass
        for i, j, c, s in product(range(4, 8), range(4, 8), range(2), (-1, 1)):
            if z[i, j].any():
                continue
            w = np.zeros_like(z)
            w[i, j, c] = s
            pred = tangent(st, z, w)
            obs = (st.step((z + w * 1e-9).ravel()).reshape(z.shape) - clean) / 1e-9
            err = float(abs(pred - obs).max())
            require(err < 1e-6, "one-sided derivative")
            center = (
                2
                * ((pos - mu[:, None, None]) * (pred * clean).sum(2)).sum((1, 2))
                / mass
            )
            samples.append(
                {
                    "heading": h,
                    "phase": k,
                    "site": [i, j, c],
                    "sign": s,
                    "center": center.tolist(),
                    "error": err,
                }
            )
    # A smooth interior control, away from the absolute-value kink.
    z = np.random.default_rng(924).uniform(0.05, 0.6, st.n)
    w = np.random.default_rng(925).uniform(-1, 1, st.n)
    y, _, jac, _ = step_with_jacobian_f64(csr_to_exact_incoming(csr), z, np.zeros(st.n))
    smooth = float(abs(jac @ w - tangent(st, z, w)).max())
    require(smooth < 1e-12 and abs(y - st.step(z)).max() < 1e-12, "smooth Jacobian")
    rows = [
        probe(h, k, p, c, e, t, m)
        for h, k, p, c, e, t, m in product(
            (0, 1),
            range(4),
            [(5, 7), (5, 5)],
            (0, 1),
            (-1e-7, 1e-5),
            (1, 4),
            ("kick", "port", "edit", "mute"),
        )
        if m != "mute" or e > 0
    ]
    return {
        "delayed": [
            probe(heading=1, xy=(5, 5 + i), onset=i, amplitude=e)
            for i in (1, 2, 3)
            for e in (-1e-7, 1e-7)
        ],
        "samples": samples,
        "probes": rows,
        "dimer": contact(),
        "smooth_error": smooth,
    }
