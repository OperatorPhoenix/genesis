"""Conditional rank floors from supplied intervals, integer orbit sizes and edge areas."""

import json
from fractions import Fraction as F
from math import ceil, gcd, isqrt, lcm

from .sign_gate import OUT, require


def divisors(n):
    return sorted(
        {d for i in range(1, isqrt(n) + 1) if n % i == 0 for d in (i, n // i)}
    )


def budgets(p, q):
    for a in divisors(p * p):
        for b in divisors(q * q):
            step = lcm(a // gcd(a, p), b // gcd(b, q))
            d = step * (1 + isqrt(2 * a * b - 1) // step)
            yield (p * d // a + q * d // b, d, a, b)


def first_edges(n):
    d = isqrt(2 * n - 1) + 1
    while d * d < 4 * n:
        for j in range(d // 2, 0, -1):
            k = d - j
            slack = 2 * j * k - n
            if slack < 0:
                break
            for a in range(slack // k + 1):
                b, r = divmod(slack - a * k, j)
                if r == 0 and a <= 2 * j and b <= 2 * k:
                    return [d, j, k, a, b]
        d += 1
    raise ValueError("outside parallelogram range")


def run():
    value = F("206.7682827")
    rows = []
    for radius in (F(".0000046"), F(".000023"), value / 1000):
        lo, hi = value - radius, value + radius
        q = 1
        while ceil(lo * q) > hi * q:
            q += 1
        p = ceil(lo * q)
        n = p * q
        unequal = min(row for row in budgets(p, q) if row[2:] != (p, q))
        edge = first_edges(n)
        cap = min(unequal[0], 2 * edge[0])
        candidates = []
        j = 1
        while 8 * lo * j * j <= cap * cap:
            for i in range(ceil(lo * j), int(hi * j) + 1):
                if gcd(i, j) == 1 and 8 * i * j <= cap * cap:
                    candidates.append((i, j))
            j += 1
        require(
            candidates == [(p, q)], "additional admissible fractions require pricing"
        )
        rows.append(
            {
                "radius": str(radius),
                "only_candidate_through_floor": candidates,
                "PQ": n,
                "simple_rank": isqrt(8 * n - 1) + 1,
                "unequal_budget_min": unequal,
                "first_possible_edges": edge,
                "rank_floor": cap,
            }
        )
    (OUT / "phase_price.json").write_text(json.dumps(rows, indent=2))
    print(rows)


if __name__ == "__main__":
    run()
