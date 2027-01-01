"""Reindex frozen histories by exact source symmetries. No trajectory generation."""

import json
from fractions import Fraction as F
from itertools import product
from math import prod

from .fabric_freeze import pinned
from .layer_ports import OUT, D, build, require

SIGNS = (-1, 1)
TABLES = list(product(SIGNS, repeat=4))
REFS = list(product(SIGNS, repeat=2))


def mixture(weights):
    # Each row is a law in order (--,-+,+-,++). Arbitrary null conditionals.
    require(
        all(len(row) == 4 and min(row) >= 0 and sum(row) == 1 for row in weights)
        and len(weights) == 4,
        "laws",
    )
    q = [[row[j] + row[j + 2] for j in (0, 1)] for row in weights]
    require(q[:2] == q[2:], "second port depends on first choice")
    result = []
    for f, v in product(TABLES, REFS):
        mass = prod(q[b][int(v[b] > 0)] for b in range(2))
        for k in range(4):
            j = int(v[k % 2] > 0)
            den = q[k][j]
            mass *= F(weights[k][2 * int(f[k] > 0) + j], den) if den else int(f[k] < 0)
        result.append(mass)
    require(sum(result) == 1, "common prior")
    for k, row in enumerate(weights):
        for index, (c, d) in enumerate(REFS):
            require(
                sum(
                    p
                    for p, (f, v) in zip(result, product(TABLES, REFS), strict=True)
                    if (f[k], v[k % 2]) == (c, d)
                )
                == row[index],
                "reconstruction",
            )
    return result


def run():
    trace = pinned(
        OUT / "layer_trace.json",
        "cc9d680a504b042afb7c6f0823f149235cc91ca5290d57cd8dfb733295436679",
    )
    sources, rows, bounds = build()
    # Reversing both source banks leaves every first-layer product unchanged.
    for j in range(len(sources)):
        require(rows[j] == [(1, 8, (j,))], "source")
    for row in rows[slice(*bounds[0])]:
        require(
            all(i % 2 == 0 and j == i + 1 and j < len(sources) for _, _, (i, j) in row),
            "paired factors",
        )
    require(
        rows[-1] == [(1, 8, (len(rows) - 1,))]
        and all(
            len(sources) <= i < len(rows) - 1
            for row in rows[bounds[0][1] : -1]
            for _, _, ids in row
            for i in ids
        ),
        "isolated reference",
    )
    cases = []
    for f, v in product(TABLES, REFS):
        effective = list(range(4)) if prod(f) < 0 else [0] * 4
        g = [f[k] * D[e] for k, e in enumerate(effective)]
        left = (g[0], g[2])
        right = (1, g[0] * g[1])
        mapping = []
        for k, e in enumerate(effective):
            a, b = divmod(k, 2)
            require(left[a] * right[b] == g[k], "factorization")
            # Relative to archived shared sign g, both banks acquire right[b].
            index = 2 * e + int(g[k] > 0)
            ref = 2 * e + int(v[b] > 0)
            mapping.append([index, ref])
            for t in range(5, 40):
                c = trace["cases"][index][t][0]
                d = trace["cases"][ref][t][1]
                require(c * f[k] > 0.74305 and d * v[b] > 0.818, "port signs")
        cases.append(
            {"first": f, "second": v, "left": left, "right": right, "indices": mapping}
        )
    sample = [
        [F(x, 10) for x in row]
        for row in ((0, 2, 0, 8), (1, 3, 4, 2), (0, 9, 0, 1), (5, 1, 0, 4))
    ]
    prior = mixture(sample)
    try:
        mixture([sample[1], *sample[1:]])
    except ValueError:
        pass
    else:
        raise AssertionError("wrong scope")
    doc = {
        "csr": trace["csr"],
        "cases": cases,
        "example": [list(map(str, row)) for row in sample],
        "prior": list(map(str, prior)),
    }
    (OUT / "table_ports.json").write_text(json.dumps(doc, indent=2))
    print(len(cases), len(cases) * 4 * 35, sum(p > 0 for p in prior))


if __name__ == "__main__":
    run()
