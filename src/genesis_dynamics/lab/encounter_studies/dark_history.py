"""Check the signed weak-probe test at two fixed times. No finite amplitude threshold inferred."""

import hashlib
import json
from fractions import Fraction as F

import numpy as np

from .dark_force import c, raw, refine, require, restored, start, step, tau, write
from .fabric_freeze import ROOT, pinned
from .gap_recoil import transport, turn
from .plane import OUT


def receipt():
    root = ROOT / "work/geodesic_correspondence"
    a = pinned(
        root / "crossinlet/audit.json",
        "a2f6cf2af67fa107a8705e050fd25293b64cdf99630847a9457feb9fb7eee53b",
    )
    b = pinned(
        root / "darkhistory/audit.json",
        "75373115fb23aa1b3647324cb03ed27833e2d8698e5686415f3b3d0636616808",
    )
    for r, owner in [(a, "remotecone"), (b, "crossinlet")]:
        require(
            hashlib.sha256((root / owner / "audit.py").read_bytes()).hexdigest()
            == r["source"],
            "owner",
        )

    def sign(r):
        e, v, x, y = [F(r[k]) for k in ("dyadic", "interval", "outer", "lu")]
        require(
            min(e, v, x, y) >= 0 and e + v + x / 10 < 1 and e + y < 1, "orientation"
        )
        return r["orientation"]

    require(
        list(map(sign, a["tight"])) == [-1, 1]
        and list(map(sign, b["endpoints"])) == [1, -1],
        "brackets",
    )
    require([sign(row["proof"]) for row in a["rows"]] == [1, 1, -1, 1], "early")
    labels = {r["label"]: sign(r["proof"]) for r in b["rows"]}
    require(
        labels
        == {
            "seam999": -1,
            "seam1001": 1,
            "L": -1,
            "R": 1,
            "cross": -1,
            "lower": 1,
            **{f"fast{i}mix{s}": -1 for i in (0, 1) for s in (-1, 1)},
        },
        "mixed",
    )
    l, r = [list(map(F, row)) for row in a["guard"]["gain"]]
    lo = F(999, 1000) * l[0] / r[1]
    hi = F(1001, 1000) * l[1] / r[0]
    require(
        F(9988, 10000) < lo < hi < F(10012, 10000) < F(1001, 1000) ** 2,
        "slow-null power ratio",
    )
    return [float(lo), float(hi)]


def run():
    bounds = receipt()
    n = 256
    L, beta = refine(n)
    clock = [raw(start(n))]
    for _ in range(8):
        clock.append(step(clock[-1]))
    trials = json.loads((OUT / "dark_force.json").read_text())["rows"]
    results = {}
    for label, weight in (
        ("left", (1, 0)),
        ("right", (0, 1)),
        ("both", (1, 1)),
        ("reverse", (1, -1)),
    ):
        z = np.zeros((2, n))
        z[0, n // 2 - 22], z[1, n // 2 + 22] = weight
        terms = []
        # Each h impulse advances only to its own next 8-boundary, then uses the mode gain.
        for t in range(2, 97, 2):
            m = (t - 1) % 8 + 1
            r, _, h, *_ = clock[m - 1]
            drive = (
                16
                * r
                * r
                * (z * z).sum(0)
                / (c + np.roll(h, 1) + np.roll(h, -1) + 32 * (1.2 * r - tau) ** 2)
            )
            a, b, H, x, y = clock[m]
            q = (a, b, H + 1j * 1e-20 * drive * (H > 0), x, y)
            for _ in range(m, 8):
                r = q[0]
                q = step(q)
            terms.append(
                restored(q, r, 8).imag @ L * 1e20 * beta ** (12 - (t + 7) // 8)
            )
            z = turn(transport(z), -H)
        response = np.sum(terms, axis=0)
        ref = next(r for r in trials if r["name"] == label and r["eps"] == 1e-4)
        target = np.array(ref["trace"][-1]["leading"]) / 1e-8
        require(abs(response - target).max() < 1e-11, "history")
        results[label] = response
    A, B = results["left"], results["right"]
    C = (results["both"] - results["reverse"]) / 2
    require(
        min(A[0], B[0]) > 100 * abs(C[0])
        and A[1] < 0 < B[1]
        and C[1] < 0
        and A[1] + 0.9988 * B[1] + 1.001 * C[1] > 0,
        "dual convention",
    )
    record = {
        "slow_ratio": bounds,
        "A": A.tolist(),
        "B": B.tolist(),
        "C": C.tolist(),
        "slow_margin": A[1] + 0.9988 * B[1] + 1.001 * C[1],
    }
    print(record)
    write("dark_history", record)


if __name__ == "__main__":
    run()
