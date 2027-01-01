"""Rational diagnostics for wrapped quadratic jets and a higher-degree alternative."""

from itertools import permutations

import numpy as np

from .jet_rank import F, grams, require, totals


def check_wrap():
    # On six sites each even output sees the entire even sublattice at radius two.
    # Rotate its uniform component by an angle proportional to the sum of x.
    forms = grams(6)
    U = np.zeros((12, 2), dtype=np.int64)
    U[::4, 0] = U[1::4, 1] = 1
    R = U @ np.array([[0, -1], [1, 0]]) @ U.T
    require(all(not (m @ R + R.T @ m).any() for m in forms) and R.any(), "wrap")
    return R.tolist()


def star(b, c):
    G = np.full((4, 4), F(0), object)
    for perm in permutations(range(4)):
        i, j, k, l = perm
        parity = sum(x > y for pos, x in enumerate(perm) for y in perm[pos + 1 :])
        G[i, j] += (-1) ** parity * b[k] * c[l]
    return G


def control():
    n = 17
    forms = grams(n)
    D = np.full((2 * n, 4), F(0), object)
    for col, j in enumerate((0, 3, 6, 9)):
        D[2 * j : 2 * j + 2, col] = [F(2), F(1)]
    for m, s in zip(forms, (1000, 820, 300)):
        require((D.T @ m @ D == s * np.eye(4, dtype=int)).all(), "projection")

    def move(z):
        x = D.T @ z / 5
        other = z - D @ x
        b, c = [D.T @ m @ other / 200 for m in forms[1:]]
        d = (b @ b) * (c @ c) - (b @ c) ** 2
        G = star(b, c)
        require(not (G @ b).any() and not (G @ c).any() and d >= 0, "fixed")
        y = x + 2 * (G + G @ G) @ x / (1 + d)
        out = other + D @ y
        require(
            (totals(z.reshape(n, 2).T) == totals(out.reshape(n, 2).T)).all(), "currents"
        )
        return out, d

    rng = np.random.default_rng(19424)
    logs = []
    for i in range(8):
        z = np.array([F(int(k), 20) for k in rng.integers(-10, 11, 2 * n)], object)
        if not i:
            z = D @ (D.T @ z / 5)
        y, d = move(z)
        require(
            (d == 0 and (y == z).all()) if i == 0 else (d > 0 and (y != z).any()),
            "motion",
        )
        logs.append({"d": str(d), "shift": str(max(abs(y - z)))})
    return logs


def pair_controls():
    # Three output coordinates on two adjacent sites. Each projected gradient
    # reaches at most two more sites, hence radius three for all outputs.
    forms = grams(13)
    z = np.random.default_rng(31).integers(-5, 6, 26)
    projected = np.stack([(m @ z)[:3] for m in forms])
    contractions = []
    for i in range(3):
        q = np.cross(projected[(i + 1) % 3], projected[(i + 2) % 3])
        residual = projected @ q
        require(residual[i] != 0 and np.count_nonzero(residual) == 1, "pair witness")
        contractions.append(residual.tolist())
    return contractions


def run():
    from .flash_rank import OUT, write
    from .jet_rank import scan

    OUT.mkdir(parents=True, exist_ok=True)
    cases = [
        (7, 0),
        (3, 1),
        (4, 1),
        (5, 1),
        (9, 1),
        (5, 2),
        (6, 2),
        (7, 2),
        (8, 2),
        (13, 2),
        (13, 3),
        (17, 4),
    ]
    logs = []
    for n, r in cases:
        a, b = [scan(n, r, p) for p in (1009, 10007)]
        require(a["null"] == b["null"], "modular mismatch")
        logs.extend([a, b])
    write(
        "jet_control",
        {
            "pairs": pair_controls(),
            "ranks": logs,
            "wrapped": check_wrap(),
            "higher": control(),
        },
    )


if __name__ == "__main__":
    run()
