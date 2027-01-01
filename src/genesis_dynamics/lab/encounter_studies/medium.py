"""Reference and incoming signal share a turn. Supply no field after launch."""

import numpy as np

from .capacity import C, F, T, compile_rows, law, require


def build(n, m, emit=True, back=True, *, square=8):
    require(n >= 3 and m in (-1, 0, 1), "medium")
    rows = []
    for j in range(n):
        base = 21 * j
        field = base + 20
        for dst in range(20):
            axis = (dst // 4) % 4
            orientation = (-1) ** dst
            row = [(1, 2, (base + i,)) for i in (16, 17)] + [
                (0, 6, (base + i,)) for i in (18, 19)
            ]
            row.extend((1, square, (base + i, base + i)) for i in (0, 1, 4, 5))
            for k in range(16):
                src = k // 4
                site = (j + (0, 0, -1, 1)[src]) % n
                addr = 21 * site + k
                same = src == axis and k % 4 < 2
                mix = src == (axis ^ 1)
                cross = 1 if axis % 2 else -1
                sign = orientation * (-1) ** k * (int(same) + int(mix) * cross)
                row.append((sign, 3 if k % 4 < 2 else 1, (addr,)))
                if back and k % 4 < 2:
                    row.append((m * sign if mix else 0, 1, (addr, field)))
            rows.append(row)
        row = [(1, 1, (21 * ((j + i) % n) + 20,)) for i in (-1, 1)]
        if emit:
            for k in (base + 8, base + 12):
                row.extend(
                    [(1, 4, (k, k)), (-1, 8, (k, k + 1)), (1, 4, (k + 1, k + 1))]
                )
        rows.append(row)
    return compile_rows(rows)


def encode(s):
    u, p, q, x, y, h = s
    return np.column_stack(
        [u + sign * c for c in (p, p, q, q, x, x, y, y, p, p) for sign in (1, -1)] + [h]
    )


def decode(z):
    return (
        (z[:, 0] + z[:, 1]) / 2,
        *[(z[:, i] - z[:, i + 1]) / 2 for i in (0, 4, 8, 12)],
        z[:, 20],
    )


def start(n, m, h, *, square=8):
    L = np.hypot(6, 8 + 2 * m * h)
    u = (L * (1 - float(T)) - float(C)) / (L + 44 + 8 * h)
    r2 = ((L - 4) * u + L * float(T) - 4 * square * u * u) / (2 * square)
    e = ((h + float(T)) * (float(C) + 2 * h + 32 * u * u) - 2 * h) / 16
    require(0 < r2 < u * u and 0 < e < u * u, "outside all-phase sector")
    return np.tile([u, np.sqrt(r2), 0.0, np.sqrt(e), 0.0, h], (n, 1)).T.copy()


def check_exact():
    results = []
    for m in (-1, 1):
        csr, st = build(5, m)
        require(st.n_edges == 648 * 5, "width")
        s = np.array(
            [
                [F(v, 1000) for v in row]
                for row in (
                    (150, 155, 165, 158, 156),
                    (80, 78, 71, 65, 62),
                    (30, -50, 49, -31, 34),
                    (18, 24, 11, -19, -7),
                    (-11, 2, 4, 8, 3),
                    (0, 9, 70, 120, 40),
                )
            ],
            object,
        )
        for _ in range(3):
            z = encode(s)
            new = np.array(
                law.step_exact_fraction(csr, z.ravel().tolist()), object
            ).reshape(z.shape)
            require(new.min() >= 0, "positive")
            actual = np.array(decode(new))
            require(np.array_equal(new, encode(actual)), "copies")
            for j in range(5):
                u, p, q, x, y, h = s[:, j]
                v, a, b, c, d, f = actual[:, j]
                l = j - 1
                r = (j + 1) % 5
                H = s[5, l] + s[5, r]
                power = 32 * u * u + 16 * (p * p + q * q)
                B = 8 + 2 * m * h
                D = C + power + (32 + 4 * h) * u + (8 + 2 * h) * (s[0, l] + s[0, r])
                require(
                    (v + T) * D == 4 * u + power
                    and f
                    == max(0, (H + 16 * (x * x + y * y)) / (C + H + 32 * u * u) - T),
                    "field",
                )
                for left, right, i, k in ((p, q, a, b), (s[3, l], s[4, r], c, d)):
                    require(
                        (left * i + right * k) * D == 6 * (left**2 + right**2)
                        and (left * k - right * i) * D == B * (left**2 + right**2),
                        "turn",
                    )
            s = np.array(actual)
        results.append(csr.csr_sha256)
    return results


if __name__ == "__main__":
    print(check_exact())
