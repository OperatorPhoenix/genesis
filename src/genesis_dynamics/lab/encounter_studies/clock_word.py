"""Exact rational word differential witness by reduction at a good prime."""

import numpy as np

from .audit import require, write

P = 65537


def inv(a):
    require(int(a) % P != 0, "unit")
    return pow(int(a), -1, P)


def mul(a, b):
    c = a[:, :1] * b + a * b[:, :1]
    c[:, 0] = a[:, 0] * b[:, 0]
    return c % P


def advance(x):
    z, y, f, l, m, g = x

    def avg(a):
        return ((6 * a + np.roll(a, 1, axis=0) + np.roll(a, -1, axis=0)) * inv(8)) % P

    u, v = avg(z), avg(y)
    den = (-mul(z, z) - mul(y, y)) % P
    den[:, 0] = (den[:, 0] + 1) % P
    rec = np.array([inv(a) for a in den[:, 0]])[:, None]
    reciprocal = (-den * rec * rec) % P
    reciprocal[:, :1] = rec
    t = mul((f + avg(f) + (mul(z, u) + mul(y, v)) * inv(2)) % P, reciprocal)
    return (
        np.array(
            [u + 2 * mul(t, z) - l, v + 2 * mul(t, y) - m, 2 * (t - f) - g, z, y, f]
        )
        % P
    )


def move(x, j):
    if j < 0:
        return np.roll(move(np.roll(x, 3, axis=0), -j), 3, axis=0)
    for _ in range(j):
        x = advance(x)
    return x


def q(x):
    return (mul(x[3], x[1]) - mul(x[4], x[0])).sum(axis=0) % P


def pivots(a):
    a = a.copy()
    cols = []
    for i, b in enumerate(a.T):
        j = len(cols)
        hit = np.flatnonzero(b[j:])
        if not hit.size:
            continue
        k = j + hit[0]
        a[[j, k]] = a[[k, j]]
        a[j] = a[j] * inv(a[j, i]) % P
        a[j + 1 :] = (a[j + 1 :] - a[j + 1 :, i : i + 1] * a[j]) % P
        cols.append(i)
    return cols


def trial(n):
    rng = np.random.default_rng(90210 + n)
    seed = rng.integers(-10, 11, (6, n))
    word = np.tile([-1, 0, 1, 2], 9)
    h = rng.integers(-9, 10, len(word))
    x = np.zeros((6, n, len(word) + 1), dtype=np.int64)
    x[:, :, 0] = seed * inv(1000) % P
    initial = q(x)
    sums = np.zeros((4, len(word)), dtype=np.int64)
    for i, j in enumerate(word):
        x = move(x, -j)
        x[[2, 5], :, 0] += h[i] * inv(100000)
        x[[2, 5], :, i + 1] += 1
        x = move(x % P, j)
        sums[j + 1, i] = 1
        require(np.array_equal(q(x), initial), "charge and all derivatives")
    grad = x[:, :, 1:].reshape(6 * n, -1)
    full = np.vstack((grad, sums))
    ranks = [len(pivots(full[: 6 * n + k])) for k in range(5)]
    print(n, ranks)
    require(ranks == list(range(6 * n - 1, 6 * n + 4)), "word dimensions")
    return {
        "n": n,
        "seed": seed.tolist(),
        "numerators": h.tolist(),
        "Q_mod": initial[0],
        "terminal_mod": x[:, :, 0].tolist(),
        "matrix": full.tolist(),
        "columns": pivots(full),
        "rows": pivots(full.T),
        "ranks": ranks,
    }


if __name__ == "__main__":
    write(
        "clock_word",
        {
            "prime": P,
            "order": "x,y,F,xlag,ylag,G by site; then sums -1,0,1,2",
            "word": [-1, 0, 1, 2] * 9,
            "seed_den": 1000,
            "step_den": 100000,
            "trials": [trial(2), trial(3)],
            "scope": "Reduced periodic section constant transversely. T^j U(h) T^(-j), left to right in chronological list. Derivatives in h, independent of numerator units. Nonvanishing minors only. No native graph, guard certificate or rate inferred.",
        },
    )
