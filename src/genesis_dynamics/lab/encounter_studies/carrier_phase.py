"""Matched spectral phases, unequal modal amplitudes. Five ticks per section."""

from fractions import Fraction as F

import numpy as np

from .carrier_renewal import r, require, setup, shape, trial, write


def exact(k):
    # Numerators over 16*8**n. y sign removes self, z is period two.
    cur = np.zeros((8, 2), dtype=object)
    cur[:, 0] = [0, 16, 0, k, 0, k, 0, 16]
    old = cur * 0
    rows = []
    for n in range(65):
        den = 16 * 8**n
        rows.append(
            [F(v, den) for v in (cur[0, 0], 8 * old[0, 0], cur[0, 1], 8 * old[0, 1])]
        )
        old, cur = (
            cur,
            np.roll(cur, 1, 0)
            + np.roll(cur, -1, 0)
            + 2 * np.roll(cur, 1, 1)
            - 64 * old,
        )
    return rows


def timing(rows, t):
    exit_n = next(i for i, row in enumerate(rows) if max(map(abs, row[2:])) > t)
    back = next(
        i for i, row in enumerate(rows) if i > exit_n and max(map(abs, row[2:])) < t
    )
    return [
        exit_n,
        back,
        next(i for i, row in enumerate(rows) if i > back and row[2] > t),
    ]


def main():
    g, step, info = setup()
    data = []
    for k in (14, 13):
        pair = []
        for j in (k, -k):
            run = trial(g, step, [0, 1, 0, j / 16, 0, j / 16, 0, 1], 0)
            rows = exact(j)
            err = np.max(
                abs(np.array(rows, float) - np.array(run["records"])[:65, 1:5] / r)
            )
            require(err < 1e-10, "section comparison")
            # All comparisons needed to keep the same event indices.
            end = timing(rows, F(1, 40))[2]
            lo = max([abs(v) for v in rows[24][2:]] + [a[2] for a in rows[25:end]])
            hi = min([max(map(abs, a[2:])) for a in rows[2:24]] + [rows[end][2]])
            bypass = rows[26][2] - rows[25][0] / 4
            trip = timing(rows, F(1, 40))
            print(j, trip, float(lo), float(hi), float(bypass), err)
            pair.append(
                {
                    "run": run,
                    "scaled_error": err,
                    "trip": trip,
                    "open_threshold": list(map(str, [lo, hi])),
                    "without_relay": str(bypass),
                    "exact_24_28": [[str(x) for x in a] for a in rows[24:29]],
                }
            )
        a, b = [np.fft.fft(t["run"]["pattern"]) for t in pair]
        require(
            np.all((a.real * b.real > 0) | ((a == 0) & (b == 0)))
            and np.max(abs(a.imag) + abs(b.imag)) < 1e-13,
            "phase",
        )
        first = [
            next(
                n
                for n, (u, v) in enumerate(zip(exact(k), exact(-k)))
                if u[i] * v[i] < 0
            )
            for i in (0, 2)
        ]
        print("first opposite R,D", first)
        data.append({"k": k, "pair": pair, "first_opposite": first})
    write(
        "carrier_phase",
        {
            "graph": info,
            "shape": shape,
            "r": r,
            "data": data,
            "columns": "n R Rlag D Dlag max_abs_F H",
            "scope": "Continuous native 0..182. Integer comparison through 64. Threshold r/40 retrospective. Removing R25/4 is arithmetic on two identical z paths. Same spatial Fourier phases within each pair, unequal moduli. Zero lag, Q=0.",
        },
    )


if __name__ == "__main__":
    main()
