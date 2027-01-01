"""Two-step joint access with single-setting sources and a shared sign."""

import json
from fractions import Fraction as F

import numpy as np

from .capacity import C, T, compile_rows, law
from .sign_gate import OUT, require

D = (1, 1, 1, -1)
L = 347 / (C + 485) - T
U = 439 / (C + 485) - T
V = 128 * (3 * U**3 - L**3) / (C + 128 * (3 * U**3 + L**3)) - T
SELF = 8 / (C + 8) - T


def build():
    sources = []
    donors = []
    for i in range(4):
        row = []
        for mask, weights in enumerate(([8] * 52, [8, 8, 7], [8, 8, 7], [8, 8, 7])):
            values = [
                D[k]
                * (-1 if k == i else 1)
                * (-1 if mask else 1)
                * (-1) ** ((k ^ i) & mask).bit_count()
                for k in range(4)
            ]
            left = (values[0], values[2])
            right = (1, values[0] * values[1])
            require([x * y for x in left for y in right] == values, "local factors")
            for w in weights:
                j = len(sources)
                sources.extend([left, right])
                row.append((1, w, (j, j + 1)))
        donors.extend([row] * 16)
    n = len(sources)
    rows = (
        [[(1, 8, (i,))] for i in range(n)]
        + donors
        + [[(1, 8, (j, j, j)) for j in range(n, n + 64)], [(1, 8, (n + 65,))]]
    )
    return sources, rows


def run():
    sources, rows = build()
    csr, step = compile_rows(rows)
    cases = []
    for k, g in enumerate(D):
        a, b = divmod(k, 2)
        for s in (-1, 1):
            exact = list(
                map(
                    F,
                    [
                        pair[b] if i % 2 else s * pair[a]
                        for i, pair in enumerate(sources)
                    ]
                    + [1] * 65
                    + [s],
                )
            )
            z = np.array(exact, float)
            record = {
                "setting": [a, b],
                "shared": s,
                "ports": [],
                "minimum": [],
                "errors": [],
            }
            for t in (1, 2):
                exact = law.step_exact_fraction(csr, exact)
                z = step.step(z)
                err = float(abs(z - np.array(exact, float)).max())
                require(err < 5e-15, "native")
                minimum = min(map(abs, exact))
                require(
                    min(map(abs, exact[-66:-2] + exact[-1:] if t == 1 else exact[-2:]))
                    > F(713, 1000),
                    "computed contacts",
                )
                if t == 1:
                    require(
                        exact[-66:-2]
                        == [s * g * (-L if j // 16 == k else U) for j in range(64)],
                        "donor levels",
                    )
                else:
                    require(
                        exact[-2:] == [s * g * V, s * (8 * SELF / (C + 8 * SELF) - T)],
                        "exact ports",
                    )
                record["minimum"].append(str(minimum))
                record["errors"].append(err)
                record["ports"].append(z[-2:].tolist())
            cases.append(record)
    ports = np.array([case["ports"][1] for case in cases]).reshape(4, 2, 2)
    score = float(np.array(D) @ np.sign(ports.prod(2)).mean(1))
    spread = np.ptp(np.sort(ports, axis=1), axis=0).max(axis=0)
    require(score == 4 and max(spread) < 5e-15, "joint table")
    doc = {
        "csr": csr.csr_sha256,
        "sites": len(rows),
        "terms": sum(map(len, rows)),
        "L": str(L),
        "U": str(U),
        "V": str(V),
        "score": score,
        "native_sorted_spread": spread.tolist(),
        "cases": cases,
    }
    (OUT / "donor_ports.json").write_text(json.dumps(doc, indent=2))
    print(
        doc["csr"],
        len(rows),
        doc["terms"],
        score,
        spread,
        max(max(c["errors"]) for c in cases),
        cases[0],
    )


if __name__ == "__main__":
    run()
