"""Pinned three-site breather. Observation never updates the state."""

import json
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

import numpy as np

from .kernel import HERE, law

DATA = json.loads((HERE / "cycle.json").read_text())
NAMES = tuple(DATA["recipes"])


@lru_cache(8)
def build(name="breather", n=11):
    from .worlds import audit

    rec = DATA["recipes"][name]
    terms = tuple(
        law.StencilTerm(s, m, tuple(map(tuple, d)), j, tuple(c))
        for s, m, d, j, c in rec["terms"]
    )
    spec = law.HomogeneousLatticeSpec(
        (n,),
        terms,
        n_species=21,
        config=law.ArcheConfig.relaxed(n_species=21),
        name=name,
    )
    csr, st = audit(spec)
    if csr.csr_sha256 != rec["hashes"][str(n)]:
        raise ValueError("Theory stencil hash mismatch")
    return csr, st


def seed(phase=0, n=11, offset=0.0, side=1, epsilon=0.0):
    a, b, _ = DATA["phases"][phase]
    z = np.zeros((n, 21))
    j = n // 2
    z[j, 2:] = b
    z[j - 1, 0], z[j + 1, 1] = (a + offset) / 2, (a - offset) / 2
    z[j + side * 2, 2] = epsilon
    return z


def read(z):
    j = len(z) // 2
    x, y, b = map(float, (z[j - 1, 0], z[j + 1, 1], z[j, 2]))
    a = x + y
    den = 2 * b - a
    if min(x, y, b, den) <= 1e-14 or np.any(z[j, 2:] != b) or np.count_nonzero(z) != 21:
        return None
    i = (x - y) / den
    if abs(i) > 0.02:
        return None
    d = 16 / 11 + 32 * a * b * b + 39 * b**3 + 76 * a * a * b
    e = 7 * b**3 - 76 * a * a * b
    nxt = [(32 * b * b * v + e) / d - 2**-20 for v in (x, y, b)]
    if min(nxt) <= 0:
        return None
    return {
        "A": a,
        "b": b,
        "I": i,
        "next": nxt,
        "centroid": (y * y - x * x) / (19 * b * b + x * x + y * y),
    }


def pulse(name, phase, side, epsilon, n=11, ticks=256, offset=0.0):
    from .runtime import digest, require

    csr, st = build(name, n)
    u = seed(phase, n, offset, side, epsilon)
    clean = seed(phase, n)
    mask = clean != 0
    oracle = np.array(law.step_exact_fraction(csr, u.ravel()), float)
    hist = [u]
    stats = []
    for t in range(1, ticks + 1):
        v = st.step(u.ravel()).reshape(u.shape)
        if t == 1:
            require(abs(oracle - v.ravel()).max() < 1e-13, "rational parity")
        require(np.array_equal(v != 0, mask), "support")
        probe = read(v)
        require(probe is not None, "branch")
        if stats and name != "weakened":
            j = n // 2
            require(
                abs(np.array(stats[-1]["next"]) - v[[j - 1, j + 1, j], [0, 1, 2]]).max()
                < 1e-13,
                "reduction",
            )
        stats.append(probe)
        hist.append(v)
        u = v
    return {
        "name": name,
        "n": n,
        "phase": phase,
        "side": side,
        "epsilon": epsilon,
        "offset": offset,
        "ticks": ticks,
        "csr": csr.csr_sha256,
        "trace": digest(np.array(hist)),
        "first": stats[0]["I"],
        "last": stats[-1]["I"],
        "drift": max(abs(r["I"] - stats[0]["I"]) for r in stats),
        "peak_centroid": max(abs(r["centroid"]) for r in stats),
        "shift": 0,
        "return_error": float(abs(hist[-1] - hist[-5]).max()),
        "half_error": float(abs(hist[-1] - hist[-3]).max()),
        "samples": [
            dict(t=i + 1, **o)
            for i, o in enumerate(stats)
            if i < 4 or i >= ticks - 4 or i + 1 in (16, 64, 128, 256)
        ],
    }


def verify():
    from .runtime import require

    rows = []
    for name, n, k, side, e in product(
        ("breather", "insulated"), (11, 16), range(4), (-1, 1), (-1e-6, 1e-6)
    ):
        r = pulse(name, k, side, e, n)
        require(
            r["drift"] < 1e-12 and (abs(r["last"]) > 1e-12) == (name == "breather"),
            "retention",
        )
        require(r["return_error"] < 1e-12 and r["half_error"] > 1e-4, "period")
        rows.append(r)
    cuts = [
        pulse(v, 0, 1, 0.0, ticks=1024, offset=0.005) for v in ("breather", "weakened")
    ]
    require(abs(cuts[1]["last"]) < 1e-12 < abs(cuts[0]["last"]), "memory ablation")
    require(
        all(r["return_error"] < 1e-10 and r["half_error"] > 1e-4 for r in cuts),
        "clock ablation",
    )
    cert = DATA["enclosure"]
    lip = Q(cert["shape_return_norm_upper"])
    require(
        lip < Q(7, 10)
        and Q(cert["center_return_error_upper"]) < (1 - lip) * Q(cert["radius"]),
        "box",
    )
    return {
        "rows": rows,
        "controls": cuts,
        "pins": DATA["pins"],
        "enclosure": cert,
        "fixed": DATA["fixed"],
    }
