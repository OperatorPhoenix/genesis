"""Exploratory transplant screen, never an autonomous encounter."""

from itertools import product

import numpy as np

from ..runtime import require
from .audit import write
from .screen import OUT, m

CASES = list(product([0.880, 0.881], [0.800, 0.801]))
N = 960
X = 350


def step(st, z):
    return st.step(z.ravel()).reshape(z.shape)


def seed(mask, x, a=m.AMP):
    return np.sign(m.seed(mask, N, x)) * a


def history(a, b):
    return seed(38, X, a) + seed(140, X + 3, b)


def incoming(k):
    c, j, v, _ = m.META[k]
    return v < 0 and m.DATA["cycles"][c][1][j - 1] < 0


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    _, st = m.compile_stencil(N, m.stencil())
    _, small = m.build(193)
    tips = []
    for a, b in CASES:
        z = history(a, b)
        for _ in range(199):
            z = step(st, z)
        require(z.any(1).sum() == 4, "clear")
        tips.append(z[550:552])
    rows = []
    for d, k in product((3, 4), sorted(filter(incoming, m.META))):
        frames = []
        for q in tips + [m.seed(177, 10, 0)[:2]]:
            z = m.seed(k, 193, 92 + d)
            z[92:94] = q
            h = []
            for i in range(80):
                z = step(small, z)
                h.append(z)
            frames.append(h)
        x = np.array(frames)

        def splits(z):
            return [
                float(np.ptp(z, axis=0).max()),
                int(np.ptp(z.any(3).sum(2), axis=0).max()),
                [int(t) for t in z.any((2, 3)).sum(1)],
            ]

        rows.append([d, k, splits(x[:4]), splits(x)])
    print(sorted(rows, key=lambda r: -r[2][0])[:6])
    write("nextscan", rows)


if __name__ == "__main__":
    main()
