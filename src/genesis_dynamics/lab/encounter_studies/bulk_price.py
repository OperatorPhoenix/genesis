"""Conditional rank floors from full bulk stabilizers, with no realizability claim."""

import json
from fractions import Fraction as F
from math import ceil, gcd, lcm

from .fabric_freeze import ROOT, pinned
from .sign_gate import OUT, require


def root(n, k):
    lo, hi = 0, 1
    while hi**k < n:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**k >= n:
            hi = mid
        else:
            lo = mid
    return hi


def divisors(n, k):
    result = [1]
    p = 2
    while n > 1:
        if p * p > n:
            p = n
        e = 0
        while n % p == 0:
            n //= p
            e += 1
        if e:
            result = [x * p**j for x in result for j in range(k * e + 1)]
        p += 1
    return sorted(result)


def price(p, q, d):
    best = None
    count = 0
    for a in divisors(q, d + 1):
        for b in divisors(p, d + 1):
            count += 1
            step = lcm(a // gcd(a, q**d), b // gcd(b, p**d))
            h = step * root(ceil(F(2 * a * b, step ** (d + 1))), d + 1)
            d1 = q**d * h // a
            d2 = p**d * h // b
            require(
                d1 * a == q**d * h
                and d2 * b == p**d * h
                and d1**d * d2 >= 2 * p**d * q,
                "stabilizer",
            )
            candidate = (d1 + d2, d1, d2, h, a, b)
            if best is None or candidate < best:
                best = candidate
    return {"p": p, "q": q, "tested": count, "rank_d1_d2_h_sQ_sP": best}


def run():
    base = ROOT / "work/geodesic_correspondence/phasebranch"
    external = pinned(
        base / "external.json",
        "f74b983833737e578877988e65435c4b2bbde1df7eef4b91abd41144012638d9",
    )
    value = F(external["value"])
    standard = F(external["standard"])
    result = []
    for d in (2, 3):
        for radius in (standard, 5 * standard, value / 1000):
            lo, hi = value - radius, value + radius
            q = 1
            while ceil(lo * q) > hi * q:
                q += 1
            p = ceil(lo * q)
            first = price(p, q, d)
            cap = first["rank_d1_d2_h_sQ_sP"][0]
            broad = root(ceil(F(2 * (d + 1) ** (d + 1) * p**d * q, d**d)), d + 1)
            candidates = []
            j = 1
            while 2 * (d + 1) ** (d + 1) * lo**d * j ** (d + 1) <= d**d * cap ** (
                d + 1
            ):
                for i in range(ceil(lo * j), int(hi * j) + 1):
                    if gcd(i, j) == 1 and 2 * (d + 1) ** (
                        d + 1
                    ) * i**d * j <= d**d * cap ** (d + 1):
                        candidates.append(price(i, j, d))
                j += 1
            best = min(candidates, key=lambda a: a["rank_d1_d2_h_sQ_sP"])
            print(d, str(radius), broad, cap, len(candidates), j - 1, best)
            result.append(
                {
                    "d": d,
                    "radius": str(radius),
                    "broad": broad,
                    "cap": cap,
                    "max_denominator": j - 1,
                    "candidates": candidates,
                    "best": best,
                }
            )
    (OUT / "bulk_price.json").write_text(json.dumps(result, indent=2))


if __name__ == "__main__":
    run()
