"""Scalar resets fixing H at sampled carrier histories. Modular tangent witnesses only."""

from itertools import combinations

import numpy as np

from .clock_word import P, inv, pivots, require, write


def operators(shape):
    n = int(np.prod(shape))

    def avg(t):
        a = t.reshape((*shape, -1))
        v = (8 - 2 * len(shape)) * a
        for i in range(len(shape)):
            v = v + np.roll(a, 1, i) + np.roll(a, -1, i)
        return (v.reshape(t.shape) * inv(8)) % P

    def read(x):
        z, y, f, l, m, g = x
        d = (z * l + y * m) % P
        b = (f + g) % P
        gh = (
            np.array(
                [
                    2 * z - avg(l) - 2 * b * l,
                    2 * y - avg(m) - 2 * b * m,
                    2 * (f - avg(g) - d),
                    2 * l - avg(z) - 2 * b * z,
                    2 * m - avg(y) - 2 * b * y,
                    2 * (g - avg(f) - d),
                ]
            )
            % P
        )
        gq = np.array([-m, l, 0 * z, y, -z, 0 * z]) % P
        H = (np.sum(x * x) - z @ avg(l) - y @ avg(m) - 2 * f @ avg(g) - 2 * b @ d) % P
        return [int(H), int((l @ y - m @ z) % P)], np.stack([gh, gq]).reshape(2, 6 * n)

    def step(x):
        z, y, f = x[:3]
        a, b, c = map(avg, x[:3])
        den = (1 - z * z - y * y) % P
        if not np.all(den):
            return None
        rec = np.array([inv(t) for t in den])
        T = (rec * ((f + c + ((z * a + y * b) % P) * inv(2)) % P)) % P
        u, v, w = np.eye(3 * n, dtype=np.int64).reshape(3, n, 3 * n)
        i, j, k = map(avg, (u, v, w))
        dt = (
            w
            + k
            + inv(2)
            * ((a[:, None] * u + b[:, None] * v + z[:, None] * i + y[:, None] * j) % P)
            + 2 * T[:, None] * ((z[:, None] * u + y[:, None] * v) % P)
        ) % P
        dt = (dt * rec[:, None]) % P
        D = (
            np.vstack(
                [
                    i + 2 * T[:, None] * u + 2 * z[:, None] * dt,
                    j + 2 * T[:, None] * v + 2 * y[:, None] * dt,
                    2 * (dt - w),
                ]
            )
            % P
        )
        t = np.stack([a + 2 * T * z, b + 2 * T * y, 2 * (T - f)])
        return np.vstack([t - x[3:], x[:3]]) % P, D

    return read, step


def panel(shape, seed, kind):
    n = int(np.prod(shape))
    read, step = operators(shape)
    init = np.random.default_rng(seed).integers(-9, 10, (6, n))
    if kind == "uniform":
        init[:] = init[:, :1]
    if kind == "line":
        init[[1, 4]] = 0
    if kind == "zeroQ":
        init[3:5] = np.roll(init[:2], 1, 1) + np.roll(init[:2], -1, 1)
    x = init * inv(10000) % P
    values, grad = read(x)
    require(len(pivots(grad)) == 2, "regular")
    basis = []
    scalar = np.r_[2 * n : 3 * n, 5 * n : 6 * n]
    I = np.eye(6 * n, dtype=np.int64)
    back = I.copy()
    stop = None
    for s in range(19):
        val, d = read(x)
        require(
            values == val and np.array_equal(grad @ back % P, d),
            "two transported integrals",
        )
        h = d[0, scalar]
        if not np.any(h):
            stop = "critical scalar"
            break
        i = np.flatnonzero(h)[0]
        a = I[:, scalar].copy()
        a[scalar[i]] = (-h * inv(h[i])) % P
        a[scalar[i], i] = 0
        pulled = back @ np.delete(a, i, axis=1) % P
        require(not np.any(grad @ pulled % P), "fixed H,Q")
        basis.append(pulled)
        if s == 18:
            break
        out = step(x)
        if out is None:
            stop = "pole"
            break
        x, D = out
        # inverse derivative [[0,I],[-I,D]]
        u, v = np.hsplit(back, 2)
        back = np.hstack([-v, u + v @ D]) % P

    def rank(times):
        return len(pivots(np.hstack([basis[j] for j in times])))

    cases = {
        tuple(range(0, k * p, p))
        for k in (3, 4, 5, 6)
        for p in range(1, 7)
        if (k - 1) * p <= 18
    }
    cases.update((0, *a) for a in combinations(range(1, 8 if n < 10 else 7), 3))
    cases.update(
        [
            (0, 2, 5, 9),
            (0, 3, 7, 12),
            (0, 1, 7, 18),
            (0, 5, 7, 16),
            (0, 2, 4, 6, 8, 10, 12, 14, 16, 18),
        ]
    )
    scores = [(t, rank(t)) for t in sorted(cases) if t[-1] < len(basis)]
    print(
        shape,
        kind,
        values,
        stop,
        [(t, r) for t, r in scores if len(set(np.diff(t))) == 1 and len(t) <= 5],
    )
    return {
        "shape": shape,
        "seed": seed,
        "kind": kind,
        "H_Q_mod": values,
        "numerators": init.tolist(),
        "available": len(basis),
        "stop": stop,
        "target": 6 * n - 2,
        "ranks": scores,
    }


if __name__ == "__main__":
    rows = [
        panel(s, 23010 + i, k)
        for i, (s, k) in enumerate(
            [
                ((2,), "generic"),
                ((3,), "generic"),
                ((7,), "generic"),
                ((2, 2, 2), "generic"),
                ((3, 3, 3), "generic"),
                ((3,), "uniform"),
                ((3,), "line"),
                ((3,), "zeroQ"),
                ((3, 3, 3), "zeroQ"),
            ]
        )
    ]
    write(
        "clock_reset",
        {
            "prime": P,
            "denominator": 10000,
            "order": "z0,z1,F,l0,l1,G",
            "rows": rows,
            "scope": "Rational differential only. Unlisted dimensions constant. Side two includes wrapped duplicates in the reduced average. Ranks modulo prime lower bound rational ranks. No native, guard, real calibration or generic upper bound inferred from deficits.",
        },
    )
