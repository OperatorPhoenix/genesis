"""Native local derivatives and independent resonance check. No real-space growing launch."""

import numpy as np

from . import medium, rail
from .local_rank import OUT, F, jets, parameters, require, write


def native(g):
    n = 7
    u, v = map(float, parameters(g))
    _, st = medium.build(n, -1, square=g) if g else rail.build(n)
    rng = np.random.default_rng(686)
    B = rng.uniform(-1, 1, (n, 2))
    psi = rng.uniform(-1, 1, (n, 2))

    def apply(e, t):
        a = u + e * B[:, 0]
        b = v + e * B[:, 1]
        x, y = t * psi.T
        if g:
            z = medium.encode([a, np.sqrt(b), np.zeros(n), x, y, np.zeros(n)])
            out = st.step(z.ravel()).reshape(n, 21)
            l, p, q, r, s, h = medium.decode(out)
            require(not h.any(), "threshold")
            return np.column_stack([l, p * p + q * q]), np.column_stack([r, s])
        out = st.step(np.array(rail.pack(a, b, x, y))).reshape(n, 12)
        r, x, y = rail.vectors(out).T
        return np.column_stack([out[:, :2].mean(1), r]), np.column_stack([x, y])

    load, J, W = jets(g)

    def stencil(kernel, z):
        return sum(float(m) * np.roll(z[:, c], -o) for (o, c), m in kernel.items())

    L = stencil(load, B)
    A = np.column_stack([stencil(row, B) for row in J])
    w = np.column_stack([stencil(row, psi) for row in W])
    e = 1e-5
    t = 1e-4
    plus, z = apply(e, t)
    minus, y = apply(-e, t)
    _, zero = apply(0, t)
    errors = [
        abs((plus - minus) / (2 * e) - A).max(),
        abs(zero / t - w).max(),
        abs((z - y) / (2 * t * e) + w * L[:, None] / 10).max(),
    ]
    require(max(errors) < 1e-6, "mixed derivative")
    return list(map(float, errors))


def check(g):
    load, J, _ = jets(g)
    a = F(3, 5)

    def det(s):
        S = (s + 1 / s + 2) / a**2 - 2

        def evaluate(row, i):
            return row.get((0, i), 0) + row.get((1, i), 0) * S

        return (1 - s * evaluate(J[0], 0)) * (
            1 - s * evaluate(J[1], 1)
        ) - s * s * evaluate(J[0], 1) * evaluate(J[1], 0)

    left = F(1)
    right = F(2)
    require(det(left) > 0 > det(right), "sign")
    for _ in range(80):
        mid = (left + right) / 2
        if det(mid) > 0:
            left = mid
        else:
            right = mid
    mu = np.sqrt(float(mid))
    q = max(np.roots([0.6, -(mu + 1 / mu), 0.6]))
    p = q**-2

    def symbol(row):
        return np.array(
            [
                sum(float(z) * p**i for (i, k), z in row.items() if k == j)
                for j in range(2)
            ]
        )

    M = np.stack(list(map(symbol, J)))
    _, _, vh = np.linalg.svd(M - np.eye(2) / mu**2)
    B = vh[-1]
    delta = symbol(load) @ B
    W = np.array([[0.6 / q, -0.8 * q], [0.8 / q, 0.6 * q]])
    V = W - np.eye(2) * 0.3 * (q + 1 / q)
    _, _, vh = np.linalg.svd(W - np.eye(2) * mu)
    wave = W @ vh[-1]
    Qe = np.eye(2) * (1 - 0.09 * (q + 1 / q) ** 2)
    Qp = V * 0.3 * (q - 1 / q)
    rhs = [float(-2 * delta * (wave @ Q @ wave) / 10) for Q in (Qe, Qp)]
    require(q > 3 and min(map(abs, rhs)) > 1e-8, "projection")
    return {
        "g": g,
        "endpoint": [str(det(F(i))) for i in (1, 2)],
        "mu": float(mu),
        "q": float(q),
        "rhs": rhs,
        "derivatives": native(g),
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    data = [check(g) for g in (0, 7, 8)]
    print(data)
    write("local_check", data)


if __name__ == "__main__":
    run()
