"""Exact terminal ranks and high-precision conditioning for strict exterior observations."""

import mpmath as mp
import numpy as np

from .plane import require, write


def rank(a):
    # Fraction-free elimination on integer 5^n W^n submatrices.
    m = a.copy()
    i = 0
    prev = 1
    for j in range(m.shape[1]):
        rows = np.flatnonzero(m[i:, j])
        if not len(rows):
            continue
        k = i + int(rows[0])
        m[[i, k]] = m[[k, i]]
        pivot = m[i, j]
        block = m[i + 1 :, j + 1 :] * pivot - m[i + 1 :, j, None] * m[i, j + 1 :]
        require(type(pivot) is int and not (block % prev).any(), "exact division")
        m[i + 1 :, j + 1 :] = block // prev
        prev = pivot
        i += 1
    return i


def condition(a, n):
    gram = a.T @ a
    vals = []
    for parity in (0, 1):
        idx = np.flatnonzero(np.arange(len(gram)) // 2 % 2 == parity)
        if len(idx):
            mat = mp.matrix(gram[np.ix_(idx, idx)].tolist())
            vals.extend(mp.eigsy(mat, eigvals_only=True))
    require(min(vals) > 0, "precision")
    return {
        "minimum": float(mp.sqrt(min(vals)) / 5**n),
        "condition": float(mp.sqrt(max(vals) / min(vals))),
    }


def absorbing(z, a, b):
    """Boundary x before shift. Scale time z by 5 to use integer series.
    At distance d the two columns are lambda^d and R lambda^d.
    Multiply a putative null X+RY by its conjugate. The norm
    b(X²+lambda²Y²)-a(1-lambda²)XY has degree <=4r+2 and cannot
    vanish identically for nonzero data (discriminant has four
    simple roots). Thus order <=4r+2. First crossing is visible
    forever at its outermost tip. Boundary parity needs 2r+2
    samples at even times, giving the matching lower bound.
    """
    d = z.shape[-1]
    lam = np.zeros(d + 1, dtype=object)
    R = lam.copy()
    lam[1] = a

    def mul(x, y):
        return np.convolve(x, y)[: d + 1]

    for i in range(2, d + 1):
        R[i] = -b * lam[i - 1] + a * mul(lam, R)[i - 1]
        lam[i] = b * R[i - 1]
    require(
        not (b * mul(R, R) + a * (R - mul(mul(lam, lam), R)) + b * mul(lam, lam)).any(),
        "conic",
    )
    power = np.zeros_like(R)
    power[0] = 1
    columns = []
    for _ in range(d // 2):
        columns[:0] = [power, mul(power, R)]
        power = mul(power, lam)
    for row in np.stack(columns, axis=1):
        require(np.array_equal(row, z[-1, 0]), "absorbing series")
        u = np.zeros((len(z) + 1, d), dtype=object)
        v = np.zeros_like(u)
        u[2:] = z[:-1, 0]
        v[:-1] = z[:, 1]
        z = np.stack((a * u - b * v, b * u + a * v), axis=1)


def study(r, a):
    b = 7 - a
    d = 4 * r + 2
    z = np.eye(d, dtype=np.int64).astype(object).reshape(-1, 2, d)
    absorbing(z, a, b)
    rows = []
    for n in range(2 * d + 1):
        require(len(z) == 2 * r + 1 + 2 * n and z[-1, 0, -2] == a**n, "tip and clock")
        left = z[:n].reshape(-1, d)
        right = z[len(z) - n :].reshape(-1, d)
        if n <= d + 1:
            l, k = rank(left), rank(right)
            require(k == l == min(n, d) - (n == d), "rank profile")
        else:
            k = d  # Injectivity persists once attained, by triangular escape.

        row = {"n": n, "rank": k, "exact_elimination": n <= d + 1}
        if k == d and n in (d + 1, 2 * d):
            row.update(condition(right, n))
        rows.append(row)
        # W = rotation after opposite one-site shifts.
        u = np.zeros((len(z) + 2, d), dtype=object)
        u[2:] = z[:, 0]
        v = np.zeros_like(u)
        v[:-2] = z[:, 1]
        z = np.stack((a * u - b * v, b * u + a * v), axis=1)
    first = next(q["n"] for q in rows if q["rank"] == d)
    print(
        r,
        a,
        first,
        [q["rank"] for q in rows[: first + 1]] if r <= 2 else "",
        [q.get("condition") for q in rows if "minimum" in q],
        flush=True,
    )
    return {"r": r, "a": a, "first": first, "rows": rows}


def run():
    with mp.workdps(100):
        write(
            "escape_rank",
            {"rows": [study(r, a) for r in (*range(7), 8, 10, 12) for a in (3, 4)]},
        )


if __name__ == "__main__":
    run()
