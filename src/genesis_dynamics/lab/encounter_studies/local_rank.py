"""Finite-support Taylor consistency. Exact full-column certificates over F_1000003."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

from .capacity import OUT, C, T, require, write

PRIME = 1000003


def parameters(g):
    u = (10 - C - 10 * T) / (54 if g else 36)
    v = (6 * u + 10 * T - 4 * g * u * u) / (2 * g) if g else u / 2 + 5 * T / 2
    return u, v


def jets(g):
    u, v = parameters(g)
    # Stencils are keyed (relative position, channel), B=(mean, reference or squared radius).
    load = {
        (0, 0): 32 + 8 * g * u if g else 18,
        (0, 1): 2 * g if g else 4,
        (-1, 0): 8,
        (1, 0): 8,
    }
    base = {(0, 0): 4 + 8 * g * u if g else 8, (0, 1): load[0, 1]}
    J = [
        {k: (base.get(k, 0) - (u + T) * d) / 10 for k, d in load.items()},
        {k: int(k == (0, 1)) - (2 if g else 1) * v * d / 10 for k, d in load.items()},
    ]
    W = [{(-1, 0): F(3, 5), (1, 1): F(-4, 5)}, {(-1, 0): F(4, 5), (1, 1): F(3, 5)}]
    return load, J, W


def mod(f):
    return f.numerator * pow(f.denominator, -1, PRIME) % PRIME


def rank(g, R, *, coupled=True):
    load, J, W = jets(g)

    def shift(x, j):
        return (x[0] + j, x[1])

    def key(b, x, y):
        if b is None:
            s = min(x[0], y[0])
            label = -1
        else:
            s, label = b
        return (label, *sorted((shift(x, -s), shift(y, -s))))

    basis = {}

    def insert(col):
        col = {k: v % PRIME for k, v in col.items() if v % PRIME}
        while col:
            pivot = max(col)
            val = col[pivot]
            if pivot not in basis:
                inv = pow(val, -1, PRIME)
                basis[pivot] = {k: (v * inv) % PRIME for k, v in col.items()}
                return
            for k, z in basis[pivot].items():
                a = (col.get(k, 0) - val * z) % PRIME
                if a:
                    col[k] = a
                else:
                    col.pop(k, None)

    def column(b, x, y):
        # Current monomial minus transported monomial. The Hessian also
        # contributes + (load at x + load at y)/10 times its transported product.
        col = {key(b, x, y): 1}
        for (i, c), (j, d) in product(W[x[1]].items(), W[y[1]].items()):
            a = shift(i, x[0])
            z = shift(j, y[0])
            weight = mod(c * d)

            def add(arg, w, col=col, a=a, z=z, weight=weight):
                idx = key(arg, a, z)
                col[idx] = col.get(idx, 0) + weight * mod(w)

            if b is None:
                add(None, -1)
                for pos in (x[0], y[0]) if coupled else ():
                    for p, e in load.items():
                        add(shift(p, pos), F(e, 10))
            else:
                for p, e in J[b[1]].items():
                    add(p, -e)
        insert(col)

    count = 0
    for k in (0, 1):
        for x, y in combinations_with_replacement(
            product(range(-R, R + 1), range(2)), 2
        ):
            if max(0, y[0]) - min(0, x[0]) <= R:
                column((0, k), x, y)
                count += 1
    mixed = len(basis)
    for d in range(R + 1):
        for i, j in product(range(2), repeat=2):
            if d or i <= j:
                column(None, (0, i), (d, j))
    return {
        "g": g,
        "span": R,
        "mixed": count,
        "mixed_rank": mixed,
        "quadratic": 4 * R + 3,
        "rank": len(basis),
        "extra": len(basis) - mixed,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    require(all(PRIME % k for k in range(2, 1001)), "prime")
    rows = []
    for R in range(7):
        for g in (0, 7, 8):
            r = rank(g, R)
            require(r["rank"] == r["quadratic"] + r["mixed"], "full rank")
            print(r, flush=True)
            rows.append(r)
    control = [rank(0, R, coupled=False) for R in range(7)]
    require(
        [r["quadratic"] - r["extra"] for r in control] == [1, 2, 4, 6, 8, 10, 12],
        "uncoupled",
    )
    print(control)
    write("local_rank", {"prime": PRIME, "rows": rows, "control": control})


if __name__ == "__main__":
    run()
