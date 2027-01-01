"""Native twelve-rail control. The original and calibrated starts use identical rows."""

from .capacity import OUT, C, F, T, compile_rows, require, write

PROPOSED = (10 - C) / 34
U = (10 - C - 10 * T) / 36
R = U / 2 + 5 * T / 2


def incoming(n):
    require(n >= 3, "distinct neighbors")
    rows = []
    weights = (6, 2, 5, 5, 3, 3, 1, 1, 3, 3, 1, 1)
    for j in range(n):
        for dst in range(12):
            signs = [1, 1] + [0] * 10
            direction = 1 if dst % 2 == 0 else -1
            for pair, sign in (
                ((1, 1),),
                ((2, 1), (4, -1), (5, -1)),
                ((2, 1), (3, 1), (4, 1)),
            )[dst // 4]:
                signs[2 * pair : 2 * pair + 2] = [direction * sign, -direction * sign]
            rows.append(
                [
                    (signs[k], weights[k], (12 * ((j + (0, -1, 1)[k // 4]) % n) + k,))
                    for k in range(12)
                ]
            )
    return rows


def build(n):
    return compile_rows(incoming(n))


def pack(u, r, x, y):
    return [
        a + sign * d
        for a, b, c, d0 in zip(u, r, x, y)
        for d in (b, c, d0)
        for _ in range(2)
        for sign in (1, -1)
    ]


def exact(n):
    csr, st = build(n)
    x = [F(3, 50)] + [F(0)] * (n - 1)
    y = [F(0), F(0), F(1, 20)] + [F(0)] * (n - 3)

    def start(u):
        return pack([u] * n, [u / 2 + 5 * T / 2] * n, x, y)

    z = start(PROPOSED)
    old = lawstep(csr, z)
    d = C + 34 * PROPOSED + 4 * (PROPOSED / 2 + 5 * T / 2)
    require(
        d > 10 and (old[0] - old[1]) / 2 == 10 * (PROPOSED / 2 + 5 * T / 2) / d,
        "offset",
    )
    require(C + 34 * U + 4 * R == 10 and 8 * U + 4 * R == 10 * (U + T), "load")
    z = start(U)
    for _ in range(12):
        z = lawstep(csr, z)
        plus = x[-1:] + x[:-1]
        minus = y[1:] + y[:1]
        x = [(3 * a - 4 * b) / 5 for a, b in zip(plus, minus)]
        y = [(4 * a + 3 * b) / 5 for a, b in zip(plus, minus)]
        require(z == pack([U] * n, [R] * n, x, y), "exact rails")
        require(
            all(
                a * a + b * b == c * c + d0 * d0
                for a, b, c, d0 in zip(x, y, plus, minus)
            ),
            "balance",
        )
    return {
        "n": n,
        "csr": csr.csr_sha256,
        "edges": st.n_edges,
        "old_D": str(d),
        "old_factor": str((10 / d) ** 2),
        "energy": str(sum(v * v for v in x + y)),
    }


def lawstep(csr, z):
    from ..kernel import law

    return law.step_exact_fraction(csr, z)


def vectors(z):
    return (z[:, ::4] - z[:, 1::4]) / 2


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    checks = [exact(n) for n in (3, 5, 8)]
    print(checks[0], float(U), float(R))
    write("rail", {"checks": checks, "U": str(U), "R": str(R)})


if __name__ == "__main__":
    main()
