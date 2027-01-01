"""Planar square port returns. Subtract the infinite fixed projection only after propagation."""

from fractions import Fraction
from functools import cache
from math import comb

import numpy as np

from .flag_exchange import require, write

T = 2.7353525200485758
SITES = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]])
DIR = np.roll(SITES, -1, axis=0) - SITES


def returns(length, offset):
    k = 2 * np.pi * (np.indices((length,) * 3).reshape(3, -1).T + offset) / length
    f = (1 + np.cos(k).sum(1)) / 4
    phase = np.exp(-1j * k @ SITES.T)
    g = np.exp(1j * k @ DIR.T)
    theta = np.arccos(f)
    cosine = np.cos(theta[:, None] * np.arange(33))
    out = np.zeros((33, 4, 4))
    for i in range(4):
        for j in range(4):
            m = (g[:, i] - 1) * (g[:, j].conj() - 1) / (16 * (1 - f * f))
            even = (1 + int(i == j)) / 2 - m
            odd = -(1 + g[:, i] * int((i - j) % 4 == 2)) / 2 - f * m
            p = phase[:, i].conj() * phase[:, j]
            out[::2, i, j] = (p * even).real @ cosine[:, ::2] / len(f)
            out[1::2, i, j] = (p * odd).real @ cosine[:, 1::2] / len(f)
            out[:, i, j] += (m * p).real.mean()
    return out


def coupled(b):
    # [(1+t) B(t) - t I] P(t) = B(t), P(0)=I
    q = b.copy()
    q[1:] += b[:-1]
    q[1] -= np.eye(4)
    p = [np.eye(4)]
    for n in range(1, 33):
        p.append(b[n] - sum(q[j] @ p[n - j] for j in range(1, n + 1)))
    return np.array(p)


@cache
def moment(n, d):
    # Coefficient at d of ((2+sum shifts)/8)^n. Split off the z direction with both stays.
    x, y, z = map(abs, map(int, d))

    def ways(a, b):
        if a < b or (a - b) % 2:
            return 0
        return comb(a, (a - b) // 2)

    return Fraction(
        sum(
            comb(n, a)
            * ways(a, x)
            * comb(n - a, b)
            * ways(b, y)
            * ways(2 * (n - a - b), 2 * z)
            for a in range(x, n + 1, 2)
            for b in range(y, n - a + 1, 2)
        ),
        8**n,
    )


def exact():
    # Polynomial Chebyshev return, with the apparent stationary denominator canceled.
    polys = [[1], [0, 1]]
    while len(polys) < 33:
        polys.append(
            [
                2 * a - b
                for a, b in zip([0] + polys[-1], polys[-2] + [0, 0], strict=True)
            ]
        )
    free = []
    for n, poly in enumerate(polys):
        rem = [0] * (n % 2) + [-v for v in poly]
        rem[0] += 1
        for i in range(2, len(rem)):
            rem[i] += rem[i - 2]
        require(not any(rem[-2:]), "division")

        def avg(coeff, at):
            return sum(v * moment(t, tuple(at)) for t, v in enumerate(coeff) if v)

        row = []
        for j in range(4):
            d = SITES[0] - SITES[j]
            u, v = DIR[0], DIR[j]
            stable = (
                avg(rem, d + u - v) - avg(rem, d + u) - avg(rem, d - v) + avg(rem, d)
            )
            osc = avg(poly, d)
            if n % 2:
                osc = -osc - (avg(poly, d + u) if j == 2 else 0)
            elif j == 0:
                osc *= 2
            row.append(osc * Fraction(1, 2) + stable * Fraction(1, 16))
        free.append(np.array([np.roll(row, i) for i in range(4)], dtype=object))
    # Launch at port zero. Each previous injection returns after a free lag.
    port = [np.array([Fraction(int(i == 0)) for i in range(4)])]
    for n in range(1, 33):
        port.append(
            -sum(free[n - s - 1] @ (port[s] + port[s + 1]) for s in range(n - 1))
            if n > 1
            else port[0] * 0
        )
    return np.array(port)


def main():
    b = returns(36, 0.5)
    p = coupled(b)
    k = np.vstack([p[:0:-1, 0, :], p[:, :, 0]])
    oracle = exact()
    error = float(abs(np.asarray(oracle, float) - p[:, :, 0]).max())
    require(error < 1e-12 and oracle[4, 0] == Fraction(-157, 512), "integer moments")
    print(error)
    diff = k - 1 / (4 * T)
    order = sorted(
        [
            (abs(diff[n + 32, i]), n, i, k[n + 32, i])
            for n in range(-32, 33)
            for i in range(4)
            if n or i
        ],
        reverse=True,
    )
    print(order[:10], p[2])
    require(abs(b - returns(40, 0.25)).max() < 1e-12, "quadrature")
    write(
        "flag_correlation",
        {
            "sites": SITES.tolist(),
            "exact_nonnegative": [list(map(str, row)) for row in oracle],
            "error": error,
            "atom": 1 / (4 * T),
            "k": k.tolist(),
            "diff": diff.tolist(),
            "top": order[:10],
            "scope": "K_n(i,0) n=-32..32 in row order. Linear infinite square only.",
        },
    )


if __name__ == "__main__":
    main()
