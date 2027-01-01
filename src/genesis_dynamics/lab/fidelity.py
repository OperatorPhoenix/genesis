"""Exact local readouts on binary64 inputs, separate from the rounded rollouts."""

import json
import os
import sys
from fractions import Fraction as Q

import numpy as np

from .encounters import board
from .inventory import OUT, PILOT, ROOT
from .kernel import law
from .runtime import digest, require
from .worlds import audit


def compare(incoming, values, drive=None):
    from arche_dynamics import readout as ar
    from arche_dynamics import schema as ac

    from theia_dynamics import readout as th
    from theia_dynamics import schema as tc

    r = []
    for module, kind in ((ar, ac.CircuitTerm), (th, tc.OneLawTermExact)):
        terms = [[kind(s, m, tuple(ids)) for s, m, ids in row] for row in incoming]
        o = module.recon_step_exact(terms, values, drive)
        require(
            o.get("max_abs_balance_residual", o.get("max_abs_fan_residual")) == 0,
            "balance",
        )
        r.append(
            [
                o[x]
                for x in [
                    "z_recon",
                    "S",
                    "D",
                    "pos_flux",
                    "neg_flux",
                    "pure_shunt_flux",
                ]
            ]
        )
    require(r[0] == r[1], "independent owner disagreement")
    return r[0]


def response(s, d):
    return law.shrink_tau_exact(Q(1, 2**20), s / (Q(16, 11) + d))


def exact_receiver(st, row, a, b):
    lo, hi = map(int, st.csr.row_off[row : row + 2])
    ids = sorted({int(j[i]) for i in range(lo, hi) for j in (st.j0, st.j1, st.j2)})
    remap = {v: k for k, v in enumerate(ids)}
    terms = [
        (
            int(np.sign(st.sm_f64[i])),
            int(st.m_f64[i]),
            [remap[int(j[i])] for j in (st.j0, st.j1, st.j2)],
        )
        for i in range(lo, hi)
    ]
    va, vb = ([Q(float(x[i])) for i in ids] for x in (a, b))
    states = [va, vb, [x + y for x, y in zip(va, vb)]]
    ans = []
    for z in states:
        fields = compare([terms] + [[] for _ in ids[1:]], z)
        ans.append([v[0] for v in fields[:3]])
    (u, x, h), (v, y, k), (w, s, d) = ans
    shared = response(x + y, h + k)
    return {
        "exact": str(w - u - v),
        "shared_only": str(shared - u - v),
        "cross": str(w - shared),
        "signal_cross": str(s - x - y),
        "load_cross": str(d - h - k),
    }


def contact():
    ref = json.loads((ROOT / "work/geodesic_capacity_theory/contact.json").read_text())
    rows = []
    for i in range(12):
        for c in (0, 1):
            j = 2 * i + c
            rows.append(
                [(1, 8, (j,))]
                + [
                    (1, 3 if c == k else 1, (j, j, 2 * ((i + dx) % 12) + k))
                    for dx in (-1, 1)
                    for k in (0, 1)
                ]
            )
    csr, _ = audit(law.GeneralHypergraphSpec.from_incoming(24, rows))
    result = []
    for r in ref["rows"]:
        a = Q(r["a"])

        def out(idx, a=a, r=r):
            z = [
                v
                for i in range(12)
                for v in ((a, a * r["sigma"]) if i in idx else (Q(0), Q(0)))
            ]
            got = compare(rows, z)[0]
            require(got == law.step_exact_fraction(csr, z), "dimer parity")
            require([i for i in range(12) if got[2 * i]] == idx, "dimer moved")
            return got[::2]

        def center(z):
            return sum(i * x for i, x in enumerate(z)) / sum(z)

        ab = out([4, 5, 6, 7])
        delta = (
            center(ab[6:])
            + 6
            - center(ab[:6])
            - center(out([6, 7]))
            + center(out([4, 5]))
        )
        require(delta == Q(r["delta_separation"]), "polarization")
        result.append(
            {
                "a": str(a),
                "sigma": r["sigma"],
                "centroid": str(delta),
                "support_shift": 0,
            }
        )
    return result


def run():
    sys.path[:0] = [str(ROOT), str(PILOT)]
    os.environ["ATLAS_NO_ORGANISM"] = "1"
    rows = [[(1, 2, (0,)), (-1, 3, (1, 1)), (0, 8, (0, 1, 2))], [(1, 4, (0, 2))], []]
    z = [Q(1, 3), Q(-1, 4), Q(1, 2)]
    u = [Q(-1, 2), Q(0), Q(1, 3)]
    csr, _ = audit(law.GeneralHypergraphSpec.from_incoming(3, rows))
    require(
        compare(rows, z, u)[0] == law.step_exact_fraction(csr, z, u), "driven parity"
    )
    data = {"contact": contact(), "driven": True, "receivers": {}}
    folder = OUT / "pairs"
    for r in json.loads((folder / "runs.json").read_text())["rows"]:
        with np.load(folder / (r["id"] + ".npz")) as f:
            h = np.zeros(tuple(f["shape"]))
            h.ravel()[f["idx"]] = f["values"]
        require(list(map(digest, h)) == r["hashes"], "archive")
        if not r["first"]:
            continue
        t = r["first"] - 1
        _, st = board(r["buffered"], r["n"])
        data["receivers"][r["id"]] = [
            exact_receiver(st, d["row"], h[0, t].ravel(), h[1, t].ravel())
            for d in r["receivers"]
        ]
    (OUT / "exact.json").write_text(json.dumps(data))


if __name__ == "__main__":
    run()
