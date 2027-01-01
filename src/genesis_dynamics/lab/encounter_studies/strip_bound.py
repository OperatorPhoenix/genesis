"""Independent directed recheck of the late half-line stock criterion, no trajectory data."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt

from .fabric_freeze import ROOT, pinned
from .stock_filter import PINS, caps, require

PIN = "c8cc6c156ab72907485921d158cb7783060c89a02c0f1eea41cee14c9ef1fab0"
C = F(16, 11)
R = F(18, 125)
T = 10**18
LIMIT = F(513, 500)


def den(r):
    return C + 32 * (F(1199, 1000) * r) ** 2


def split(P, Q, depth=24):
    # f tracks sums on contiguous sites of one parity. Use the minimal starting width.
    H = F(2667, 10000)
    low = F(57, 500)
    require(
        low < 10 / (10 * C + F(6, 5) * (50 + 40 * H)) and den(low) > 2, "initial bounds"
    )
    f = [[k * int(H * T) for k in range(2 * depth + 2)] for _ in range(2)]
    for _ in range(depth):
        d = den(low)

        # Lower roots and upper denominator yield an upper bound via Cauchy.
        def root(v):
            return isqrt(int(v * T * T))

        ceil_d = ceil(d * T)
        z = root(d)
        result = []
        for source, prev, p in ((f[0], f[1], P), (f[1], f[0], Q)):
            even = [0]
            for k in range(1, len(prev) - 1):
                s = prev[k - 1] + prev[k + 1]
                b = k * int(d * T) + s
                even.append(-((-k * s * T) // b))
            options = [
                (ceil(den(r) * T), root(den(r) - 16 * r * r * p)) for r in (low, R)
            ]
            out = [0]
            for k in range(1, len(even) - 1):
                b = even[k - 1] + even[k + 1] + (k - 1) * ceil_d
                least = min(((k - 1) * z + w) ** 2 // (b + e) for e, w in options)
                out.append(min(source[k], k * int(H * T), k * T - least))
            result.append(out)
        v = 40 / (C / low**2 + 152 * F(36, 25))
        low = max(low, F(int(T * 10 / (C / v + 60 + 48 * H)), T))
        f = result
        H = F(max(a[1] for a in f), T)
        require(low <= R and 0 <= H <= F(2667, 10000), "iteration")
    return [F(row[1], T) for row in reversed(f)]


@lru_cache(maxsize=1)
def review():
    raw = pinned(ROOT / "work/geodesic_correspondence/stockstrip/audit.json", PIN)
    require(
        raw["depth"] == 24
        and raw["scale"] == 10**12
        and dict(caps())[LIMIT] < F(918696, 10**6),
        "setup",
    )
    clock = pinned(
        ROOT / "work/geodesic_correspondence/sourcefront/audit.json",
        PINS["sourcefront"],
    )
    require(
        sum(b for _, b in clock["guard"]["power"]) * 1000 <= 2048 * clock["scale"],
        "global",
    )
    return check_cover(raw["rows"], 32)


def check_cover(rows, parts):
    data = []
    for rec in rows:
        M = F(rec["stock"])
        require(len(rec["caps"]) == rec["parts"] == parts, "partition")
        best = 0
        for i, row in enumerate(rec["caps"]):
            a, b = F(i, 2 * parts), F(i + 1, 2 * parts)
            fields = split(min(LIMIT, M * b), min(LIMIT, M * (1 - a)))
            require(
                all(
                    v <= F(cap, 10**12) for v, cap in zip(fields, row[:2], strict=True)
                ),
                "fields",
            )
            x, y = [(3 + 8 * h - 3 * h * h) / (5 * (1 + h * h)) for h in fields]
            upper = max(r * x + (1 - r) * y for r in (a, b))
            require(ceil(upper * 10**9) <= row[4], "interval")
            best = max(best, upper)
        require(ceil(best * 10**9) <= rec["upper"], "whole cover")
        data.append((M, F(rec["upper"], 10**9)))
    return tuple(data)


def screen(
    *, nominal_line, positive_outward_limsup, speed, eventual_stock=None, sigma=0
):
    """Exact synchronized weak-clock family with exponential tails. No moving-source hypothesis.
    Finite snapshots cannot supply eventual_stock. Speed in sites per walk on chosen side.
    """
    if (
        nominal_line is not True
        or positive_outward_limsup is not True
        or type(speed) not in (F, int)
    ):
        return "unresolved"
    table = review()
    if speed > dict(table)[F(256, 125)]:
        return "exclude global speed"
    if (
        type(eventual_stock) not in (F, int)
        or type(sigma) not in (F, int)
        or min(sigma, eventual_stock) < 0
    ):
        return "unresolved"
    if any(eventual_stock <= m and speed > max(sigma, d) for m, d in table):
        return "exclude joint stock and speed"
    return "unresolved"


if __name__ == "__main__":
    print([(float(m), float(v)) for m, v in review()])
