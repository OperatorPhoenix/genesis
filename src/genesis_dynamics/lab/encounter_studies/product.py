"""Eight-register reciprocal product control with local normalization."""

from itertools import product as pairs

import numpy as np

from .rail import OUT, C, F, T, compile_rows, lawstep, require, write
from .rail_current import flow_pair


def incoming(n, w):
    require(n >= 3 and w in (0, 1), "product")
    rows = []
    for j in range(n):
        l = 8 * ((j - 1) % n)
        r = 8 * ((j + 1) % n)
        for i in range(8):
            lane = max(0, i // 2 - 1)
            direction = (-1) ** i
            coef = ((1, 1, 0, 0, 0, 0), (0, 0, 1, 0, -1, -1), (0, 0, 1, 1, 1, 0))[lane]
            terms = []
            blocks = [
                (0, 0, 6),
                (0, 2, 6),
                (2, 0, 6),
                (2, 2, 4),
                (4, 0, 6),
                (4, 2, 2),
                (0, 6, 6),
                (2, 6, 2),
            ]
            for idx, (a, b, m) in enumerate(blocks):
                sign = 1 if idx < 2 else direction * coef[idx - 2]
                terms.extend(
                    (sign * (-1) ** (u + v), m, (l + a + u, r + b + v))
                    for u, v in pairs((0, 1), repeat=2)
                )
            if w:
                for k in (8 * j + 4, 8 * j + 6):
                    terms.extend(
                        [(1, 1, (k, k)), (1, 1, (k + 1, k + 1)), (-1, 2, (k, k + 1))]
                    )
            rows.append(terms)
    return rows


def build(n, w):
    return compile_rows(incoming(n, w))


def encode(u, r, x, y):
    return np.column_stack([u + sign * z for z in (r, r, x, y) for sign in (1, -1)])


def decode(z):
    return ((z[:, 0] + z[:, 1]) / 2, *[(z[:, i] - z[:, i + 1]) / 2 for i in (0, 4, 6)])


def wave(z):
    _, r, x, y = decode(z)
    return np.stack((x / r, y / r))


def transport(a):
    l, r = np.roll(a[0], 1), np.roll(a[1], -1)
    return np.stack(((3 * l - 4 * r) / 5, (4 * l + 3 * r) / 5))


def exact(w):
    n = 5
    csr, st = build(n, w)
    require(st.n_edges == 8 * n * (32 + 6 * w), "count")
    r = np.array([F(k, 1000) for k in (111, 137, 128, 121, 143)], object)
    t = np.array([F(k, 1000) for k in (1200, 1201, 1204, 1200, 1202)], object)
    z = encode(
        t * r,
        r,
        r * np.array([F(k, 100) for k in (9, -2, 0, 5, 3)]),
        r * np.array([F(k, 100) for k in (1, 4, -7, 2, 0)]),
    )
    old = None
    norms = []
    for tick in range(6):
        u, r, x, y = decode(z)
        D = C + 152 * np.roll(u, 1) * np.roll(u, -1) + 8 * w * u * u
        pair = np.roll(r, 1) * np.roll(r, -1)
        v = np.array(lawstep(csr, z.ravel().tolist()), object).reshape(z.shape)
        b = wave(v)
        require((b == transport(wave(z))).all(), "rotation")
        a = (48 * pair + 4 * w * (x * x + y * y)) / D - T
        radius = 40 * pair / D
        require(
            (encode(a, radius, b[0] * radius, b[1] * radius) == v).all()
            and min(v.flat) > 0,
            "exact",
        )
        h, p, N = flow_pair(wave(z), b)
        norms.append([str(sum(h[0])), str(sum(p[0])), str(sum(N))])
        if old:
            for (density, flux), after in zip(old, (h, p)):
                require(
                    all(
                        after[0][j] - density[j] == flux[j - 1] - flux[j]
                        for j in range(n)
                    ),
                    "current",
                )
        old = (h, p)
        z = v
    require(len(set(map(tuple, norms))) == 1, "totals")
    return {"w": w, "csr": csr.csr_sha256, "totals": norms[0], "r0": float(radius[0])}


def bounds():
    lo, hi = F(1, 10), F(3, 20)
    a, b = F(1199, 1000), F(121, 100)
    low = 40 / (C / lo**2 + 152 * b * b + 8 * b * b * hi**2 / lo**2)
    high = 40 / (C / hi**2 + 152 * a * a)
    lower = F(6, 5) - T / low
    upper = F(6, 5) + hi**2 * F(1, 25) / (10 * lo**2) - T / high
    require(lo < low < high < hi and a < lower < upper < b, "trap")
    return [str(v) for v in (low, high, lower, upper)]


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = [exact(w) for w in (0, 1)]
    require(
        rows[0]["totals"] == rows[1]["totals"] and rows[0]["r0"] != rows[1]["r0"],
        "common read",
    )
    print(rows, [float(F(v)) for v in bounds()])
    write("product", {"rows": rows, "trap": bounds()})


if __name__ == "__main__":
    run()
