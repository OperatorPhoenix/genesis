"""Operational variation at declared precision. No identification with joules."""

import itertools

import numpy as np

from .kernel import law
from .runtime import Universe, digest, require
from .worlds import audit


def ledger(csr, h):
    from theia_dynamics.resultant import (
        compute_trajectory_metabolic_ledger,
        recon_internal_transition_work_q24,
    )

    z = np.asarray(h, float).reshape(len(h), -1)
    require(
        len(z) > 1 and z.shape[1] == csr.n_coords and np.isfinite(z).all(), "history"
    )
    f = z.astype("f")
    owner = compute_trajectory_metabolic_ledger(csr, list(f))
    q = sum(
        int(recon_internal_transition_work_q24(csr, a, b)["work_q24"])
        for a, b in itertools.pairwise(f)
    )
    require(q == owner["total_work_q24"], "Q24")
    path = abs(np.diff(z, axis=0)).sum(0)
    net = abs(z[-1] - z[0])
    return {
        "path": path.sum(),
        "net": net.sum(),
        "return": (path - net).sum(),
        "mass_change": abs(z[-1]).sum() - abs(z[0]).sum(),
        "q24": q,
        "steps": len(z) - 1,
        "owner": owner,
        "csr": csr.csr_sha256,
        "hash": digest(z),
    }


def cycle(connected=True, active=True, reset=False, ticks=32):
    # Alternating negative self-loop. A distinct receiver loads only the downstream branch.
    rows = [[(-1, 8, (0,))], [(1, 4, (0,))] if connected else []]
    csr, st = audit(law.GeneralHypergraphSpec.from_incoming(2, rows))
    z = np.array([0.8 if active else 0, 0])
    h = [z]
    resets = []
    for i in range(ticks):
        z = st.step(z)
        h.append(z)
        if reset and i % 2 == 1:
            resets.append([len(h) - 1, z[1]])
            z = z.copy()
            z[1] = 0
            h.append(z)
    h = np.array(h)
    delta = abs(np.diff(h, axis=0))
    cost = sum(abs(a) for _, a in resets)
    return {
        "connected": connected,
        "active": active,
        "ticks": ticks,
        "source": delta[:, 0].sum(),
        "load": delta[:, 1].sum() - cost,
        "resets": resets,
        "reset_cost": cost,
        "initialization": abs(h[0]).sum(),
        "drive": 0,
        "frames": h,
        "ledger": ledger(csr, h),
    }


def entropy(h, bins):
    # Uniform coordinate-time sample from the full state.
    counts = np.histogram(h, bins=bins, range=(-1, 1))[0]
    p = counts[counts > 0] / counts.sum()
    return float(-p @ np.log2(p))


def verify():
    from .bench import owners

    owners()
    from .clock_trials import locate

    surveys = []
    for tag, world, heading, damage in [
        ("rest", "roller", 0, 0),
        ("moving", "roller", 1, 0),
        ("buffered", "buffered", 1, 0),
        ("bound", "well", 1, 0),
        ("damaged", "roller", 1, 1.0),
        ("spread", "roller", 1, 0.001),
        ("recovering", "roller", 1, 1e-9),
    ]:
        u = Universe(world=world, heading=heading)
        h = [u.z.copy()]
        if damage:
            h[0].flat[np.argmax(abs(h[0]))] *= 1 - damage
        for _ in range(64):
            h.append(u._step(h[-1]))
        distance = 0
        first = None
        prev = None
        for i, z in enumerate(h):
            r = locate(z) if z.ndim == 3 else None
            if r is None:
                distance = None
                break
            if prev is not None:
                distance += int(abs((np.subtract(r[0], prev) + 6) % 12 - 6).sum())
            prev = r[0]
            if distance == 16 and first is None:
                first = i
        reference = u.frames(0, 0)[0]
        for _ in range(64):
            reference = u._step(reference)
        recovery = float(abs(reference - h[-1]).max())
        if tag == "recovering":
            require(recovery < 1e-13, "failed recovery")
        surveys.append(
            {
                "tag": tag,
                "config": u.config,
                "damage": damage,
                "final_error": recovery,
                "support": [int(np.count_nonzero(z)) for z in h],
                "preparation": abs(u.z).sum(),
                "edit": abs(h[0] - u.z).sum(),
                "activity": ledger(u.csr, h),
                "distance": distance,
                "at_16": ledger(u.csr, h[: first + 1]) if first else None,
                "entropy": [entropy(h, b) for b in (4, 16, 256)],
                "mean_square": np.mean(np.square(h)),
            }
        )
    runs = [cycle(), cycle(False), cycle(active=False), cycle(reset=True)]
    require(
        runs[0]["load"] > 0 == runs[1]["load"] == runs[2]["load"]
        and runs[3]["reset_cost"] > 0
        and runs[0]["source"] == runs[1]["source"],
        "load control",
    )
    for r in runs:
        require(
            abs(r["source"] + r["load"] + r["reset_cost"] - r["ledger"]["path"])
            < 1e-10,
            "balance",
        )
    csr, st = audit(law.GeneralHypergraphSpec.from_incoming(1, [[(1, 8, (0, 0))]]))
    trials = []
    for i in range(101):
        z = np.array([i / 100])
        for _ in range(64):
            z = st.step(z)
        trials.append([i / 100, float(z[0])])
    threshold = min(x for x, y in trials if y > 0.5)
    require(0.2 < threshold < 0.4, "latch barrier")
    return {
        "worlds": surveys,
        "cycles": runs,
        "threshold": threshold,
        "latch": trials,
        "latch_csr": csr.csr_sha256,
        "scope": "Coordinate-time histogram, 4/16/256 equal bins on [-1,1]. Mean square is a probe only.",
    }
