"""Opposite-class stock and transport bounds. One walk is two native ticks."""

from fractions import Fraction as F
from math import ceil

import numpy as np

from .strip_bound import LIMIT, ROOT, C, R, den, pinned, require, split

PIN = "c3f33bad4fb3f348610726ddb5ce0c99c56f36792dfed970172708770e45c516"
A, B = F(722, 1000), F(185, 1000)


def verify():
    data = pinned(ROOT / "work/geodesic_correspondence/nearby/audit.json", PIN)
    grid = {}
    for k, h, cap in data["grid"]:
        field = split(LIMIT, F(k, 1000))[0]
        require(field <= F(h, 10**12), "opposite field")
        c = (3 + 8 * field - 3 * field**2) / (5 * (1 + field**2))
        require(ceil(c * 10**9) <= cap, "diagonal")
        grid[k] = F(cap, 10**9)
        require(grid[k] <= A + B * F(max(k - 2, 0), 1000), "left endpoint")
    require(list(grid) == list(range(0, 1027, 2)), "coverage")
    top = max(grid.values())
    require(top == F(data["upper"]) == F(883767882, 10**9), "uniform")
    speed = F(3, 4)
    require((speed - A) / B == F(data["near"]) == F(28, 185), "mean")
    for k, rate in data["rates"]:
        require(F(rate) == (speed - grid[k]) / (top - grid[k]), "fraction")
    return (speed - grid[100]) / (top - grid[100])


def adjacent(q):
    """Depth two without any local opposite-stock assumption before the last source."""
    from math import isqrt

    H, low = F(2667, 10000), F(114, 1000)
    v = 40 / (C / low**2 + 152 * F(6, 5) ** 2)
    low1 = 10 / (C / v + F(6, 5) * (50 + 40 * H))
    weak = 2 * H / (den(low) + 2 * H)

    def root(x):
        scale = 10**24
        return F(isqrt(int(x * scale**2)), scale)

    def preceding(k):
        # Own class at offsets -2,0,2. No q used for radius or either strip.
        return min(
            k * H,
            max(
                k
                - ((k - 1) * root(den(low)) + root(den(r) - 16 * r * r * LIMIT)) ** 2
                / (2 * k * weak + (k - 1) * den(low) + den(r))
                for r in (low, R)
            ),
        )

    load = preceding(1) + preceding(3)
    s = 2 * load / (2 * den(low1) + load)
    return max((s + 16 * r * r * q) / (den(r) + s) for r in (low1, R))


def proximity():
    data = pinned(
        ROOT / "work/geodesic_correspondence/proximity/audit.json",
        "f5a87bf84183fd846f927d190f29f3d2751338b9c5eb3ed715b9d8a7723e3bec",
    )
    for row in data["rows"]:
        d, k = row["depth"], row["K"]
        q = F(row["threshold"], 1000)
        # At lag l the source is at most 2(l-1) away, then l inverse steps.
        # Only odd offsets at output can belong to the opposite class.
        require(k == (1 if d == 2 else 3 * d - 3) and d % 2 == 0, "reach")
        h = split(LIMIT, q, d)[0]
        if d == 2:
            require(
                abs(adjacent(q) - h) < F(1, 10**15), "depth two independent endpoints"
            )
        require(h <= F(row["h"], 10**12), "field")
        cap = F(row["cap"])
        require(
            (3 + 8 * h - 3 * h * h) / (5 * (1 + h * h)) <= cap < F(row["speed"]),
            "speed",
        )
        require(
            F(row["fraction"]) == (F(row["speed"]) - cap) / (F(883767882, 10**9) - cap),
            "rate",
        )
    return data["rows"]


def transport(wave, parity):
    """Finite diagnostic for zero-padded normalized A frames, no startup inference."""
    t, _, n = wave.shape
    j = np.arange(n) - n // 2
    power = wave**2
    own = power * ((j + np.arange(t)[:, None, None]) % 2 == parity)
    x, y = own.transpose(1, 0, 2)
    p = x + y
    other = power.sum(1) - p
    mass = p[0].sum()
    require(mass > 0 and np.max(abs(p.sum(1) - mass)) < 1e-12, "class")
    edge = float(np.max(power[:, :, [0, -1]]))
    require(edge < 1e-26, "edge")
    # Half-site bins j+1/2 have x(j)^2 and y(j+1)^2.
    rails = x[:, :-1] + y[:, 1:]
    flux = x[1:] - np.pad(y[:-1, 1:], ((0, 0), (0, 1)))
    cdf = rails.cumsum(1)
    require(np.max(abs(np.diff(cdf, axis=0) + flux[:, 1:])) < 1e-13, "cut")
    travel = abs(cdf[-1] - cdf[0]).sum()
    path = abs(flux).sum()
    site = abs((p[-1] - p[0]).cumsum()).sum()
    require(travel <= path + 1e-11 and abs(site - travel) <= mass + 1e-11, "transport")
    sums = np.pad(other[1:], ((0, 0), (73, 72))).cumsum(1)
    q = sums[:, 145:] - sums[:, :-145]
    slack = (float(A) + float(B) * q) * p[1:] - abs(flux)
    return {
        "edge": edge,
        "half": travel,
        "site": site,
        "path": path,
        "minimum": float(slack.min()),
    }
