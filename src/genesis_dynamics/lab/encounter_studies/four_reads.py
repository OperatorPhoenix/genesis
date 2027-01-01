"""Exact upper bound on four free point samples via the full temporal Gram."""

from fractions import Fraction
from itertools import combinations

import numpy as np

from .flag_selector import BAR, V, require, write


def first_failure(gram, price):
    # Positive leading minors suffice for a strict upper bound.
    h = price * 4**13 * np.eye(len(gram), dtype=np.int64).astype(object) - 10**6 * gram
    prev = 1
    for j in range(len(h)):
        p = h[j, j]
        if p <= 0:
            return j + 1
        block = h[j + 1 :, j + 1 :]
        block[:] = (p * block - h[j + 1 :, j, None] * h[j, None, j + 1 :]) // prev
        prev = p
    return None


def main():
    pairs = list(combinations(range(8), 2))
    u = np.eye(28, dtype=np.int64)[None, None, None, :, :]
    coin = (np.ones((8, 8), dtype=np.int64) - 4 * np.eye(8, dtype=np.int64))[list(BAR)]
    minors = np.array(
        [
            [coin[i, a] * coin[j, b] - coin[j, a] * coin[i, b] for a, b in pairs]
            for i, j in pairs
        ]
    )
    require(not (minors % 4).any(), "dyadic coin")
    c = minors // 4
    require(np.array_equal(c.T @ c, 16 * u[0, 0, 0]), "coin orthogonal")
    kernels = [4**12 * u[0, 0, 0]]
    frob = []
    # Every impulse column has norm 4^t, so the 28-term int64 sums fit.
    for t in range(1, 13):
        v = c @ u
        u = np.zeros((2 * t + 1,) * 3 + (28, 28), dtype=np.int64)
        for j, (a, b) in enumerate(pairs):
            d = 1 - (V[a] + V[b]).astype(int)
            u[tuple(slice(x, x + 2 * t - 1) for x in d) + (j,)] = v[..., j, :]
        if t % 4 == 0:
            block = u[t + t // 2, t, t]
            kernels.append(block * 4 ** (12 - t))
            frob.append(str(Fraction(sum(int(x) ** 2 for x in block.flat), 16**t)))
    g = np.block(
        [
            [kernels[i - j] if i >= j else kernels[j - i].T for j in range(4)]
            for i in range(4)
        ]
    ).astype(object)
    failures = [first_failure(g, p) for p in (288888, 288889)]
    require(failures == [111, None], "four-sample bracket")
    data = {
        "sections": [0, 4, 8, 12],
        "x": [0, 2, 4, 6],
        "frobenius_squared": frob,
        "dimension": len(g),
        "first_nonpositive_pivot": failures,
        "average_sup_bracket_millionths": [288888, 288889],
        "scope": "Free Z on the infinite lattice, arbitrary initial field. At least one of four single-site powers below .288889 of nonzero total. Bracket on supremum of average only.",
    }
    print(data)
    write("four_reads", data)


if __name__ == "__main__":
    main()
