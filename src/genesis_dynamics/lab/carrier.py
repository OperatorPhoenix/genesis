"""Six-channel mobile memory. Displacements are measured after each native tick."""

import json
from functools import lru_cache
from itertools import product

import numpy as np

from .kernel import HERE, law
from .runtime import digest, require

DATA = json.loads((HERE / "carrier.json").read_text())
A, B = DATA["A"], DATA["b"]


@lru_cache(6)
def build(name="carrier", n=13):
    from .worlds import audit

    rec = DATA[name]
    terms = tuple(
        law.StencilTerm(s, m, tuple(map(tuple, d)), j, tuple(c))
        for s, m, d, j, c in rec["terms"]
    )
    spec = law.HomogeneousLatticeSpec(
        (n,), terms, n_species=6, config=law.ArcheConfig.relaxed(n_species=6), name=name
    )
    require(spec.is_reflection_symmetric(), "reflection")
    csr, st = audit(spec)
    require(csr.csr_sha256 == rec["hashes"][str(n)], "carrier pin")
    return csr, st


def seed(n=13, side=1, phase=0, d=0.04, pulse=0.0, aligned=False, start=5):
    z = np.zeros((n, 6))
    for j in (0, 1):
        p = (phase + (0 if aligned else j)) % 4
        z[(start + j * side) % n, p % 2 :: 2] = (1 if p < 2 else -1) * np.array(
            [(A + (1 - 2 * j) * d) / 2, B, B]
        )
    z[(start + 2 * side) % n, phase % 2] = pulse * (1 if phase % 4 < 2 else -1)
    return z


def read(z):
    """Infer chirality, rear site and clock independently from exact support."""
    support = np.flatnonzero(z.any(1))
    if len(support) != 2:
        return None
    for start in support:
        for side in (-1, 1):
            end = (start + side) % len(z)
            if end not in support:
                continue
            p = int(z[start, 3] != 0) + 2 * int(z[start, 2:4].sum() < 0)
            if z[start, 1 - p % 2 :: 2].any() or z[end, p % 2 :: 2].any():
                continue
            x, b, h = z[start, p % 2 :: 2] * (1 if p < 2 else -1)
            y, c, k = z[end, (p + 1) % 2 :: 2] * (1 if (p + 1) % 4 < 2 else -1)
            if min(x, y, b) <= 0 or max(abs(b - v) for v in (h, c, k)) >= 1e-11:
                continue
            den = 2 * b - x - y
            if abs(den) <= 1e-12:
                continue
            return {
                "site": int(start),
                "side": side,
                "phase": p,
                "I": float((x - y) / den),
                "A": float(x + y),
                "b": float(b),
            }
    return None


def experiment(n, side, phase, d, e, cut=False, ticks=256):
    csr, st = build("detuned" if cut else "carrier", n)
    z = seed(n, side, phase, d, e)
    start = digest(z)
    exact = z.ravel()
    inv = None
    err = 0.0
    for t in range(1, ticks + 1):
        z = st.step(z.ravel()).reshape(z.shape)
        if t <= 2:
            exact = law.step_exact_fraction(csr, exact)
            require(abs(z.ravel() - np.array(exact, float)).max() < 1e-13, "exact step")
        if t < 2:
            continue
        r = read(z)
        require(
            r
            and (r["site"], r["side"], r["phase"])
            == ((5 + t * side) % n, side, (phase + t) % 4),
            "phase or transport",
        )
        if inv is None:
            inv = r["I"]
        err = max(err, abs(r["I"] - inv))
    if not cut:
        require(err < 1e-12, "invariant drift")
        if e:
            require(np.sign(inv) == np.sign(e), "pulse sign")
        else:
            require(abs(inv - d / (2 * B - A)) < 1e-12, "initial polarization")
    return {
        "n": n,
        "side": side,
        "phase": phase,
        "d": d,
        "pulse": e,
        "cut": cut,
        "ticks": ticks,
        "csr": csr.csr_sha256,
        "start": start,
        "end": digest(z),
        "first_I": inv,
        "final_I": r["I"],
        "error": err,
        "travel": side * ticks,
    }


def ignite(kind, seed_id):
    _, st = build()
    rng = np.random.default_rng(seed_id)
    if kind == "independent":
        z = np.zeros((13, 6))
        z[5:7] = rng.uniform(-1, 1, (2, 6))
    elif kind == "quadrature":
        z = np.sign(
            seed(side=int(rng.choice([-1, 1])), phase=int(rng.integers(4)), d=0)
        ) * rng.uniform(0.05, 0.95, (13, 6))
    else:
        raise ValueError(kind)
    start = digest(z)
    seen = []
    for t in range(129):
        if t >= 96:
            seen.append(read(z))
        if t < 128:
            z = st.step(z.ravel()).reshape(z.shape)
    tag = "other" if z.any() else "extinct"
    if all(seen):
        u = seen[0]
        if all(
            r["side"] == u["side"]
            and r["site"] == (u["site"] + i * u["side"]) % len(z)
            and r["phase"] == (u["phase"] + i) % 4
            and abs(r["I"] - u["I"]) < 1e-9
            and abs(r["A"] - A) + abs(r["b"] - B) < 1e-9
            for i, r in enumerate(seen)
        ):
            tag = "right" if u["side"] == 1 else "left"
    return {
        "kind": kind,
        "seed": seed_id,
        "tag": tag,
        "start": start,
        "end": digest(z),
        "last": seen[-1],
    }


def verify():
    _, st = build()
    require(not st.step(seed(aligned=True).ravel()).any(), "alignment control")
    pulses = [
        experiment(n, s, k, 0, e)
        for n, s, k, e in product(
            (12, 13), (-1, 1), range(4), (-2e-7, -1e-8, 0, 1e-8, 2e-7)
        )
    ]
    prepared = [
        experiment(n, s, k, d, 0)
        for n, s, k, d in product((12, 13), (-1, 1), range(4), (-0.12, 0.12))
    ]
    cuts = [experiment(13, s, 0, 0.04, 0, True, 512) for s in (-1, 1)]
    trials = [
        ignite(kind, i)
        for kind in ["independent", "quadrature"]
        for i in range(77300, 77428)
    ]
    return {
        "pins": DATA["pins"],
        "pulses": pulses,
        "prepared": prepared,
        "detuned": cuts,
        "aligned": "extinct",
        "ignition": trials,
    }
