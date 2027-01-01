"""Preparation sensitivity. Empty, partial and phase controls."""

import numpy as np

from ..runtime import require
from .record import CASES, OUT, WRITERS, has, m, pair, step, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 288
    x = 132
    _, st = m.build(n)
    rows = []
    for j, (gap, c) in enumerate(WRITERS):
        conditions = [
            (17, d, 0, 0)
            for d in (0, -1e-7, 1e-7, -1e-6, 1e-6, -1e-5, 1e-5, -1e-4, 1e-4)
        ]
        conditions.extend(
            [
                (238, 0, 0, 0),
                (17, 0, 0, 1),
                (17, 0, 0, -1),
                (17, 0, 1, 0),
                (17, 0, 2, 0),
                (17, 0, 3, 0),
            ]
        )
        for k, d, omit, shift in conditions:
            bits = []
            actual = []
            for a, b in CASES:
                z = (
                    pair(38, x, n, a) * (omit != 1)
                    + pair(140, x + 3, n, b) * (omit != 2)
                    + pair(k, x + gap + shift, n, c + d) * (omit != 3)
                )
                tail = []
                for t in range(1, 121):
                    z = step(st, z)
                    require(not z[[0, -1]].any(), "seam")
                    if t >= 100:
                        tail.append(has(z, x + t + 2, 78))
                bits.append(int(all(tail)))
                actual.append((np.flatnonzero(z[x:].any(1))).tolist())
            rows.append(
                {
                    "j": j,
                    "mask": k,
                    "delta": d,
                    "omit": omit,
                    "shift": shift,
                    "bits": bits,
                    "sites": actual,
                }
            )
            print(j, k, d, omit, shift, bits, flush=True)
    write("record_checks", rows)


if __name__ == "__main__":
    main()
