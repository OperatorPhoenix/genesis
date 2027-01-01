"""Six autonomous updates. Compare active donor layers against exact level recursion."""

import json
from itertools import product
from math import prod

import numpy as np

from .donor_ports import OUT, C, D, T, compile_rows, require

KEYS = [(e, i) for e in product((-1, 1), repeat=4) if prod(e) == 1 for i in range(4)]
STAGES = [(459, 12), (463, 10), (428, 9), (429, 9)]


def split(z):
    return [8] * (z // 8) + ([z % 8] if z % 8 else [])


def build():
    sources = []
    rows = []
    index = {}

    def layer(parts, count):
        start = len(rows)
        for key, row in zip(KEYS, parts, strict=True):
            index[key] = len(rows)
            rows.extend([row] * count)
        return start, len(rows)

    first = []
    for e, i in KEYS:
        row = []
        for mask in range(4):
            v = [
                e[k] * (-1 if mask else 1) * (-1) ** ((mask & (k ^ i)).bit_count())
                for k in range(4)
            ]
            for w in split(19 if mask else 395):
                j = len(sources)
                sources.extend([(v[0], v[2]), (1, v[1] * v[0])])
                row.append((1, w, (j, j + 1)))
        first.append(row)
    rows.extend([[(1, 8, (i,))] for i in range(len(sources))])
    bounds = [layer(first, 58)]

    def cubes(key, z):
        return [(1, w, (index[key] + k,) * 3) for k, w in enumerate(split(z))]

    for stage, (z, w) in enumerate(STAGES):
        parts = []
        for e, i in KEYS:
            row = cubes((e, i), z)
            for j in range(4):
                if j != i:
                    f = tuple(-x if k in (i, j) else x for k, x in enumerate(e))
                    row += cubes((f, j), w)
            parts.append(row)
        bounds.append(layer(parts, 16 if stage == 3 else 58))
    last = []
    for i in range(4):
        last += cubes((tuple(-x if k == i else x for k, x in enumerate(D)), i), 128)
    rows.append(last)
    rows.append([(1, 8, (len(rows),))])
    return sources, rows, bounds


def run():
    sources, rows, bounds = build()
    csr, step = compile_rows(rows)
    lo = 338 / (C + 452) - T
    hi = 414 / (C + 452) - T
    levels = [(lo, hi)]
    for z, w in STAGES:
        a, b = z * lo**3, 3 * w * hi**3
        c, d = (z + 2 * w) * hi**3, w * lo**3
        lo, hi = (a - b) / (C + a + b) - T, (c - d) / (C + c + d) - T
        levels.append((lo, hi))
    V = 128 * (3 * hi**3 - lo**3) / (C + 128 * (3 * hi**3 + lo**3)) - T
    cases = []
    for k, s in product(range(4), (-1, 1)):
        x = np.ones(len(rows))
        x[: len(sources)] = [
            v[k % 2] if i % 2 else s * v[k // 2] for i, v in enumerate(sources)
        ]
        x[-1] = s
        ref = s
        checks = []
        for t in range(6):
            x = step.step(x)
            ref = 8 * ref / (C + 8 * abs(ref)) - T * s
            if t < 5:
                start, end = bounds[t]
                target = np.repeat(
                    [s * e[k] * float(levels[t][int(i != k)]) for e, i in KEYS],
                    (end - start) // 32,
                )
                actual = x[start:end]
            else:
                actual = x[-2:-1]
                target = np.array([float(s * D[k] * V)])
            err = max(float(np.max(abs(actual - target))), abs(float(ref) - x[-1]))
            low = min(float(np.min(abs(actual))), abs(float(x[-1])))
            require(err < 1e-13 and low > 0.743, "active contacts")
            checks.append([low, float(np.min(abs(x))), float(err)])
        cases.append(
            {
                "setting": list(divmod(k, 2)),
                "shared": s,
                "active_min_global_min_error": checks,
                "ports": x[-2:].tolist(),
            }
        )
    ports = np.array([c["ports"] for c in cases]).reshape(4, 2, 2)
    score = float(np.array(D) @ np.sign(ports.prod(2)).mean(1))
    require(score == 4, "table")
    doc = {
        "csr": csr.csr_sha256,
        "sites": len(rows),
        "terms": sum(map(len, rows)),
        "levels": [list(map(float, p)) for p in levels],
        "output": float(V),
        "score": score,
        "spread": np.ptp(np.sort(ports, axis=1), axis=0).max(axis=0).tolist(),
        "cases": cases,
    }
    (OUT / "layer_ports.json").write_text(json.dumps(doc, indent=2))
    print(
        {k: v for k, v in doc.items() if k != "cases"},
        np.max([p[2] for c in cases for p in c["active_min_global_min_error"]]),
    )


if __name__ == "__main__":
    run()
