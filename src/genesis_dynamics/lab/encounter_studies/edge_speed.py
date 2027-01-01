"""One-section front transmission and adjacent axial currents on the resolved wedge graph."""

from itertools import combinations

import numpy as np
import sympy as sp

from .flag_selector import EDGES, V, require, write

PAIRS = list(combinations(range(8), 2))
S, X = sp.symbols("s x")
T = X**2


def matrices():
    U = sp.ones(8) / 4 - sp.eye(8)
    C = sp.diag(
        sp.Matrix(
            [
                [U[i, a] * U[j, b] - U[i, b] * U[j, a] for a, b in PAIRS]
                for i, j in PAIRS
            ]
        ),
        1,
    )
    P = sp.diag(*[int(V[i, 0] + V[j, 0]) for i, j in PAIRS], 0)
    require(C * C == sp.eye(29), "wedge coin")
    return C, P


def check(C, P):
    base = 64 * T**3 - 144 * T**2 + 91 * T - 16
    axial = base + 10 * S * T + S**2 * (16 * T**2 - 37 * T + 16)
    require(
        sp.expand(axial.diff(S) - 32 * S * (T - 1) ** 2 - 10 * T * (1 - S)) == 0,
        "monotone in turn",
    )
    # All positive-degree coefficients after translation are positive.
    z = sp.Symbol("z")
    shifted = sp.Poly(
        (64 * z**3 - 144 * z**2 + 91 * z - 16).subs(z, z + sp.Rational(131, 100)), z
    )
    lo, hi = sp.Rational(114486084, 10**8), sp.Rational(114486085, 10**8)
    require(
        all(q > 0 for q in shifted.all_coeffs()[:-1])
        and lo**2 > sp.Rational(131, 100)
        and base.subs(X, lo) < 0 < base.subs(X, hi),
        "upper root",
    )
    require(
        (C * P * C - P).charpoly(X).as_expr() == sp.expand(X**17 * (T - 1) ** 6), "idle"
    )
    plus = [PAIRS.index((0, i)) for i in range(2, 8)]
    minus = [PAIRS.index((1, i)) for i in range(2, 8)]
    tests = []
    for d, edge in enumerate(EDGES):
        l = sp.Matrix([sp.Rational(int(4 * v), 4) for v in edge])
        require(l.dot(l) == 1 and C[:28, :28] * l == -l, "edge reflection")
        a, b = l[plus, :], l[minus, :]
        prod = sp.Rational(3 if d < 2 else 2, 16)
        require(
            a.dot(b) == sp.Rational(1, 8) and a.dot(a) * b.dot(b) == prod**2,
            "rank-one geometry",
        )
        q = sp.eye(28) + (S - 1) * l * l.T
        link = (C[:28, :28] * q).extract(plus, minus)
        require(link == -sp.eye(6) / 4 + (1 - S) * a * b.T, "leading transmission")
        # Similarity scales the stored coordinate by c, so the off-diagonal
        # coefficients become 1 and -c². At s=1 use polynomial continuity.
        K = q.row_join(l).col_join((-(1 - S**2) * l.T).row_join(sp.Matrix([[S]])))
        Ki = q.row_join(-l).col_join(((1 - S**2) * l.T).row_join(sp.Matrix([[S]])))
        require((K * Ki - sp.eye(29)).expand() == sp.zeros(29), "similarity inverse")
        if d in (0, 1, 2):
            expected = (
                X**15 * (T - 1) ** 4 * axial / 64
                if d < 2
                else X**17 * (T - 1) ** 5 * (T - (1 + S) / 2)
            )
            require(
                sp.expand((Ki * C * P * C * K - P).charpoly(X).as_expr() - expected)
                == 0,
                "current determinant",
            )
        # Check all six choices directly in the unscaled orthogonal coordinates.
        for turn in (0.0, 0.1, 8 / 17, 1.0):
            swap = np.eye(29)
            swap[:28, :28] += (turn - 1) * np.outer(edge, edge)
            swap[:28, -1] = np.sqrt(1 - turn**2) * edge
            swap[-1, :28] = -swap[:28, -1]
            swap[-1, -1] = turn
            step = np.array(C, float) @ swap
            block = step[np.ix_(plus, minus)]
            residual = abs(block - np.array(link.subs(S, turn), float)).max()
            sv = np.linalg.svd(block, compute_uv=False)
            D = np.array(P, float)
            radius = max(abs(np.linalg.eigvalsh(step.T @ D @ step - D)))
            require(
                residual < 1e-14
                and sv[-1] > 0.10634
                and sv[0] < 0.29385
                and radius < float(hi if d < 2 else 1) + 1e-13,
                "direct blocks",
            )
            tests.append([d, turn, sv[-1], sv[0], radius, residual])
    return {
        "axial": str(axial),
        "transverse": "x^17 (x²-1)^5 (x²-(1+s)/2)",
        "idle": "x^17 (x²-1)^6",
        "upper_root": [str(lo), str(hi)],
        "speed_upper": str(hi / 2),
        "front_bounds": ["(sqrt(41)-3)/32", "(sqrt(41)+3)/32"],
        "columns": ["direction", "s", "min_sv", "max_sv", "radius", "block_error"],
        "tests": tests,
        "scope": "Uniform local current bound per normalized power, resolved section. The maximizing local vector need not sustain that speed. Transmission is for an empty leading plane.",
    }


def main():
    data = check(*matrices())
    print(data["upper_root"], data["speed_upper"], max(t[-1] for t in data["tests"]))
    write("edge_speed", data)


if __name__ == "__main__":
    main()
