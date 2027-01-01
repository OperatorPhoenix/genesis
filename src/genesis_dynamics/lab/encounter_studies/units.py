"""Continuous perturbations of a single populated phase in the ordinary plane vacuum."""

import json
from collections import Counter
from itertools import combinations, product

import numpy as np

from ..kernel import ROOT
from ..runtime import require
from .audit import write
from .plane import build
from .screen import OUT

A = 0.44349298343239363


def run(st, n, edits, ticks):
    b = np.where((np.arange(n) - n // 2) % 8 < 4, 1, -1)
    vac = b[:, None] * b[None, :]
    z = np.zeros((n, n, 4))
    z[:, :, 0] = A * vac
    for x, y, r in edits:
        z[n // 2 + y, n // 2 + x, 0] *= r
    for t in range(1, ticks + 1):
        for _ in range(4):
            z = st.step(z.ravel()).reshape(z.shape)
        u = z[:, :, 0] * vac
        err = float(abs(abs(u) - A).max())
        yield t, u, err


def shape(u, t):
    y, x = np.where(u < 0)
    return sorted(
        [
            [int(i - len(u) // 2 - 2 * t), int(j - len(u) // 2 - 2 * t)]
            for i, j in zip(x, y)
        ]
    )


def seeds():
    for x, y in product(range(4), repeat=2):
        for r in [
            0,
            1e-8,
            1e-6,
            1e-5,
            0.001,
            0.01,
            0.03,
            0.05,
            0.1,
            0.2,
            0.5,
            -1e-6,
            -0.001,
            -0.01,
            -0.1,
        ]:
            yield [(x, y, r)]
    spots = list(product(range(3), repeat=2))
    for k in [2, 3]:
        for sites in combinations(spots, k):
            for r in (0, 0.001, 0.01, 0.05, 0.1):
                yield [(x, y, r) for x, y in sites]
    rng = np.random.default_rng(227)
    for _ in range(500):
        yield [
            (
                int(x),
                int(y),
                float(rng.choice([0, 0.000001, 0.002, 0.01, 0.04, 0.1, -0.01, -1])),
            )
            for x, y in rng.choice(spots, int(rng.integers(2, 4)), replace=False)
        ]


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    ref = json.loads((ROOT / "work/geodesic_fabric/unit_results.json").read_text())
    _, st = build(48)
    checks = []
    for q in ref["equal"] + ref["launch"]:
        if "seed" in q:
            edits = [(0, 0, float(q["seed"]) / A)]
        else:
            w, h, d, r = [(2, 2, 2, -2), (2, 3, 2, -1), (6, 4, 1, 1.5)][len(checks)]
            edits = [(d * i, d * j, r) for i, j in product(range(w), range(h))]
            require(sum(abs(1 - v) for _, _, v in edits) == 12, "L1")
        for t, u, err in run(st, 48, edits, 9):
            if t >= q["t"]:
                require(err < 0.01 and shape(u, t) == q["shape"], "receipt")
        checks.append({"input": edits, "shape": q["shape"], "entry": q["t"]})
    rows = []
    for edits in seeds():
        for t, u, err in run(st, 48, edits, 9):
            if err < 0.01:
                break
        rows.append([edits, t, err, len(shape(u, t)), int((u == 0).sum())])
    print(
        Counter(t for e, t, r, k, z in rows),
        Counter(k for e, t, r, k, z in rows if r < 0.01),
        sum(r >= 0.01 for e, t, r, k, z in rows),
        flush=True,
    )
    more = []
    if any(r >= 0.01 for e, t, r, k, z in rows):
        _, big = build(144)
        for edits, t, r, k, z in rows:
            if r < 0.01:
                continue
            for t, u, err in run(big, 144, edits, 32):
                if err < 0.01:
                    break
            more.append(
                [
                    edits,
                    t,
                    err,
                    len(shape(u, t)),
                    int((u == 0).sum()),
                    int((abs(u - A) >= 0.01).sum()),
                ]
            )
    print(len(more), sum(r >= 0.01 for e, t, r, k, z, c in more))
    write("units", {"checks": checks, "screen": rows, "longer": more})


if __name__ == "__main__":
    main()
