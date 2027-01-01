"""Trial 19424. Cycle labels are readouts only. No table in step()."""

import json
from fractions import Fraction as Q
from functools import lru_cache

import numpy as np

from .architecture import amplitude
from .kernel import HERE, law
from .runtime import digest, require
from .worlds import audit

DATA = json.loads((HERE / "momentum.json").read_text())
AMP = amplitude(8)
META = {}
for cycle, (seq, dx, _) in enumerate(DATA["cycles"]):
    v = Q(sum(dx), len(dx))
    for k, mask in enumerate(seq):
        META[mask] = (cycle, k, v, sum(dx[:k]) - k * v)


@lru_cache(6)
def build(n=33):
    require(10 <= n <= 512, "ring size")
    terms = stencil()
    return compile_stencil(n, terms)


def stencil():
    return tuple(
        law.StencilTerm(
            s,
            8,
            tuple(((a // 4 - 1 - j) * d,) for a in ids),
            k,
            tuple(a % 4 for a in ids),
        )
        for j, bank in enumerate(DATA["shells"])
        for d in (1, -1)
        for k, row in enumerate(bank)
        for s, ids in row
    )


def compile_stencil(n, terms):
    spec = law.HomogeneousLatticeSpec(
        (n,),
        terms,
        n_species=4,
        config=law.ArcheConfig.relaxed(n_species=4),
        name="velocity survey",
    )
    require(spec.is_reflection_symmetric(), "mirror")
    csr, st = audit(spec)
    if str(n) in DATA["hashes"]:
        require(csr.csr_sha256 == DATA["hashes"][str(n)], "pin")
    return csr, st


def seed(mask=7, n=33, x=5, stimulus="none"):
    require(
        0 <= mask < 256 and n >= 10 and stimulus in ("pulse", "negative", "none"),
        "preparation",
    )
    z = np.zeros((n, 4))
    z[[x % n, (x + 1) % n]] = AMP * (1 - 2 * ((mask >> np.arange(8)) & 1)).reshape(2, 4)
    if stimulus != "none":
        a = AMP * np.array([[-1] * 4, [1, -1, -1, 1]])
        z[[(x - 1) % n, (x + 2) % n]] = a if stimulus == "pulse" else a[::-1]
    return z


def read(z):
    active = z.any(1)
    left = np.flatnonzero(active & ~np.roll(active, 1))
    if len(left) != 1 or active.sum() != 2:
        return None
    x = int(left[0])
    pair = z[[x, (x + 1) % len(z)]]
    if abs(pair).min() <= 0.49 or np.ptp(abs(pair)) > 1e-10:
        return None
    mask = int((pair.ravel() < 0) @ (1 << np.arange(8)))
    if mask not in META:
        return None
    a, b = (np.sign(pair[:, 1:3]) * np.sign(pair[:, 0:1] * pair[:, 3:4])).T
    c, k, v, chi = META[mask]
    return {
        "x": x,
        "mask": mask,
        "phase": k,
        "cycle": c,
        "j": int((b[0] * a[1] - a[0] * b[1]) / 2),
        "v": str(v),
        "chi": str(chi),
    }


def replay(z, ticks, quotient=None):
    csr, st = build(len(z))
    start = z.copy()
    previous = None
    trace = []
    failures = []
    positions = []
    for t in range(ticks + 1):
        live = z.any(1)
        left = np.flatnonzero(live & ~np.roll(live, 1))
        pos = None
        if live.sum() == 2 and len(left) == 1:
            pos = int(left[0])
            if positions and positions[-1] is not None:
                diff = (pos - positions[-1] + len(z) // 2) % len(z) - len(z) // 2
                pos = positions[-1] + diff if abs(diff) <= 1 else None
        positions.append(pos)
        r = read(z)
        if r:
            x = r["x"]
            if previous:
                dx = (x - previous["x"] + len(z) // 2) % len(z) - len(z) // 2
                if abs(dx) <= 1:
                    x = previous["unwrapped"] + dx
            r.update(unwrapped=x, corrected=str(x - Q(r["chi"])))
        if quotient is not None and previous:
            label, rule = quotient
            pred = rule[label[previous["mask"]]]
            if (
                not r
                or label[r["mask"]] != pred
                or r["unwrapped"] - previous["unwrapped"] != previous["j"]
            ):
                failures.append(t)
        trace.append(r)
        previous = r
        z = st.step(z.ravel()).reshape(z.shape)
    return {
        "csr": csr.csr_sha256,
        "start": start,
        "positions": positions,
        "trace": trace,
        "fallback": failures,
        "after_next": digest(z),
    }


def finite():
    """Count signed cubic products on unit glyphs. Check the common amplitude branch separately."""
    csr, st = build(13)
    transitions = {}
    for mask in META:
        z = seed(mask, 13)
        x = np.sign(z).ravel().astype(int)
        p = x[st.j0] * x[st.j1] * x[st.j2]
        signal = np.bincount(st.edge_tgt, weights=p * st.sm_f64, minlength=x.size)
        load = np.bincount(st.edge_tgt, weights=abs(p) * st.m_f64, minlength=x.size)
        require(
            np.all((signal == 0) | ((abs(signal) == 16) & (load == 16))),
            "uniform recurrence",
        )
        y = st.step(z.ravel())
        require(
            np.array_equal(np.sign(y), np.sign(signal))
            and abs(y - np.array(law.step_exact_fraction(csr, z.ravel()), float)).max()
            < 1e-13,
            "rational check",
        )
        nxt = read(y.reshape(z.shape))
        r = read(z)
        require(
            nxt
            and nxt["x"] - 5 == r["j"]
            and nxt["cycle"] == r["cycle"]
            and nxt["x"] - 5 - Q(nxt["chi"]) + Q(r["chi"]) == Q(r["v"]),
            "current",
        )
        transitions[mask] = nxt["mask"]
    require(set(transitions.values()) == set(META), "closure")
    return transitions


def collisions():
    _, st = build(39)
    constraints = []
    for row in DATA["rank"]:
        l, r = row["left"], row["right"]
        z = seed(l, 39, 17) + seed(r, 39, 19 + row["gap"])
        a = seed(l, 39, 17)
        b = z - a
        controls = []
        for _ in range(row["silent_at"]):
            require(z.any(), "early extinction")
            z, a, b = (st.step(t.ravel()).reshape(z.shape) for t in (z, a, b))
            controls.append([int(np.count_nonzero(z)), float(abs(z - a - b).max())])
        require(not z.any() and a.any() and b.any(), "collision control")
        constraints.append({"pair": row, "history": controls})
    return constraints
