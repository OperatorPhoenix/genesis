"""Topology and matched peak, bond and support readouts for the 3210 extension."""

import json

import numpy as np

from ..kernel import ROOT, law
from ..runtime import digest, require
from ..worlds import audit
from .audit import write
from .overtake import base_terms
from .screen import OUT, m


def build(n):
    rule = json.loads((ROOT / "work/geodesic_mass/hunt227.json").read_text())[0]["rule"]
    terms = base_terms(rule)
    for i, j, r, s in [
        (3, 2, 1, 1),
        (3, 2, -1, 1),
        (2, 1, 0, -1),
        (1, 0, 0, 1),
        (0, 3, 0, 1),
    ]:
        terms.append(law.StencilTerm(s, 1, ((r,),), j, (i,)))
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(terms),
        n_species=4,
        config=law.ArcheConfig.relaxed(n_species=4),
        name="44176-3210",
    )
    require(spec.is_reflection_symmetric(), "rule")
    csr, st = audit(spec)
    require(st.n_edges == 37 * n, "edge count")
    return csr, st


def simulate(n):
    csr, st = build(n)
    mid = n // 2
    a = m.seed(24, n, mid - 114)
    require(m.AMP == 0.8835465099212567, "seed")
    z = np.stack([a, a[::-1], a + a[::-1], a * 0])
    logs = []
    first = None
    errors = []
    for t in range(545):
        require(not z[:, [0, -1]].any() and not z[3].any(), "seam")
        residual = abs(z[2] - z[0] - z[1] + z[3]).max()
        if first is None and residual > 1e-12:
            first = t
        errors.append(max(abs(z[2] - z[2, ::-1]).max(), abs(z[0] - z[1, ::-1]).max()))
        if t >= 520:
            readings = []
            for w in (z[0], z[2]):
                e = (w[:mid] ** 2).sum(1)
                readings.append(
                    {
                        "peak": int(e.argmax()) - mid,
                        "bond": int((e[1:] + e[:-1]).argmax()) - mid,
                        "high": (
                            np.flatnonzero(abs(w[:mid]).max(1) > 0.4) - mid
                        ).tolist(),
                        "power": e[-8:].tolist(),
                        "components": w[mid - 8 : mid].tolist(),
                    }
                )
            logs.append([t, residual, readings])
        if t < 544:
            old = z
            z = np.stack([st.step(q.ravel()).reshape(n, 4) for q in old[:3]] + [old[3]])
            if t in (0, 543) and n == 512:
                ref = np.asarray(law.step_exact_fraction(csr, old[2].ravel()), float)
                require(abs(z[2].ravel() - ref).max() < 1e-13, "oracle")
    print(
        n,
        first,
        max(errors),
        [(r["peak"], r["bond"], r["high"], r["power"][-5:]) for r in logs[-1][2]],
    )
    return {
        "n": n,
        "csr": csr.csr_sha256,
        "first": first,
        "mirror": max(errors),
        "logs": logs,
        "central": digest(z[:, mid - 128 : mid + 128]),
    }


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    a, b = map(simulate, (512, 640))
    require(a["central"] == b["central"], "domain")
    left, joint = a["logs"][-1][2]
    require(
        a["mirror"] < 1e-12
        and (left["peak"], joint["peak"]) == (-4, -3)
        and left["bond"] == joint["bond"] == -4
        and left["high"] == joint["high"] == [-4, -3],
        "polarization",
    )
    write("slow", [a, b])


if __name__ == "__main__":
    main()
