"""Finite temporal projections. Exact correlations and rank, numerical squared projections."""

from fractions import Fraction as F
from functools import cache

import mpmath as mp
import numpy as np

from .flag_correlation import moment
from .flag_selector import EDGES, require, write
from .flag_square import field

SPANS = (0, 1, 2, 4, 8, 16, 32, 64)
DIST = (0, 1, 2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 65)
N = max(SPANS)
POINTS = [(0, 0, 0)] + [
    (d * x, d * y, d * z)
    for x, y, z in ((1, 0, 0), (0, 1, 0), (1, 1, 1))
    for d in DIST[1:]
]


@cache
def coeff(n, x, y, z):
    return moment(n, tuple(sorted(map(abs, (x, y, z)), reverse=True)))


def wedge():
    # Autocorrelation symbol m+(1-m)T_n(f) on even steps,
    # m+(-1/2-fm)T_n(f) on odd, m=(1-cos kx)/(8(1-f²)).
    polys = [[1], [0, 1]]
    out = {d: [] for d in POINTS}
    probe = np.array([0.56, 0.35, -1.2])
    v = EDGES[0]
    w = field(probe)
    f = (1 + np.cos(probe).sum()) / 4
    error = 0.0
    for n in range(2 * N + 1):
        if n >= 2:
            polys.append(
                [
                    2 * a - b
                    for a, b in zip([0] + polys[-1], polys[-2] + [0, 0], strict=True)
                ]
            )
        t = polys[n]
        r = [0] * (n % 2) + [-a for a in t]
        r[0] += 1
        for i in range(2, len(r)):
            r[i] += r[i - 2]
        require(not any(r[-2:]), "exact cancellation")
        scale = F(-1, 2) if n % 2 else F(1)
        predicted = (1 - np.cos(probe[0])) / (8 * (1 - f * f)) * (
            1 - f ** (n % 2) * np.cos(n * np.arccos(f))
        ) + float(scale) * np.cos(n * np.arccos(f))
        error = max(error, abs(EDGES[0] @ v - predicted))
        v = w @ v
        for x, y, z in POINTS if n <= N else [(0, 0, 0)]:
            osc = sum(a * coeff(i, x, y, z) for i, a in enumerate(t) if a)
            flat = sum(
                a
                * (
                    2 * coeff(i, x, y, z)
                    - coeff(i, x - 1, y, z)
                    - coeff(i, x + 1, y, z)
                )
                for i, a in enumerate(r)
                if a
            )
            out[x, y, z].append(scale * osc + F(flat, 16))
    require(error < 1e-12, "28-channel symbol")
    return out, error


def line():
    # Gather x from left and y from right. Scale by 5 each step.
    x, y = {0: 1}, {}
    cols = {j: [] for j in (*DIST, *[-j for j in DIST if j])}
    for n in range(2 * N + 1):
        for j, col in cols.items():
            col.append(F(x.get(j, 0), 5**n))
        pairs = {j: (x.get(j - 1, 0), y.get(j + 1, 0)) for j in range(-n - 1, n + 2, 2)}
        x = {j: 3 * a - 4 * b for j, (a, b) in pairs.items()}
        y = {j: 4 * a + 3 * b for j, (a, b) in pairs.items()}
    return cols


def rank_test(c):
    # Full leading minors modulo a prime imply full rank over Q.
    p = 1000003
    r = np.array(
        [int(a.numerator) * pow(int(a.denominator), -1, p) % p for a in c], np.int64
    )
    ix = np.arange(len(c))
    g = r[abs(ix[:, None] - ix)]
    for j in ix:
        require(g[j, j] != 0, "leading minor")
        g[j + 1 :, j + 1 :] = (
            g[j + 1 :, j + 1 :]
            - g[j + 1 :, j, None] * g[j, None, j + 1 :] * pow(int(g[j, j]), -1, p)
        ) % p


def project(c, targets, prec):
    # Toeplitz innovations in chronological order. Use the centered 2n+1 RHS for each span.
    with mp.workdps(prec):

        def convert(x):
            return mp.mpf(int(x.numerator)) / int(x.denominator)

        corr = list(map(convert, c))
        a = [mp.mpf(1)]
        norm = corr[0]
        filters = []
        for j in range(len(c)):
            if j:
                k = -mp.fdot(a, corr[j:0:-1]) / norm
                b = a + [mp.mpf(0)]
                a = [u + k * v for u, v in zip(b, b[::-1], strict=True)]
                norm *= 1 - k * k
            require(norm > 0, "positive innovation")
            filters.append([q / mp.sqrt(norm) for q in a])
        out = {}
        for key, rhs in targets.items():
            values = list(map(convert, rhs))
            row = []
            for n in SPANS:
                t = values[N - n : N + n + 1]
                val = mp.fsum(
                    mp.fdot(q, t[: i + 1][::-1]) ** 2
                    for i, q in enumerate(filters[: len(t)])
                )
                row.append(float(val))
            out[key] = row
        return out, float(norm)


def main():
    w, err = wedge()
    l = line()
    out = {
        "scope": "Unit translated copies. Projection norm squared onto signed times -N through N on infinite lattices. Finite angular test only. No uniform rate, feedback simulation or native nonlinear claim.",
        "N": SPANS,
        "rank": [2 * n + 1 for n in SPANS],
        "rank_modulus": 1000003,
        "symbol_error": err,
    }
    for key, c, targets in [
        (
            "wedge",
            w[0, 0, 0],
            {str(d): [w[d][abs(n)] for n in range(-N, N + 1)] for d in POINTS},
        ),
        (
            "line",
            l[0],
            {
                str(d): [l[d if n >= 0 else -d][abs(n)] for n in range(-N, N + 1)]
                for d in DIST
            },
        ),
    ]:
        rank_test(c)
        q, _ = project(c, targets, 100)
        r, norm = project(c, targets, 155)
        diff = max(abs(x - y) for d in q for x, y in zip(q[d], r[d], strict=True))
        require(
            diff < 1e-13
            and all(
                min(t) >= 0 and max(t) <= 1 and min(np.diff(t)) >= -1e-14
                for t in r.values()
            ),
            "nested squared projections",
        )
        require(all(x == 1 for x in next(iter(r.values()))), "origin")
        out[key] = {"squared": r, "precision_delta": diff, "final_innovation": norm}
        print(key, diff, norm, [(d, v[-1]) for d, v in r.items()])
    write("far_cone", out)


if __name__ == "__main__":
    main()
