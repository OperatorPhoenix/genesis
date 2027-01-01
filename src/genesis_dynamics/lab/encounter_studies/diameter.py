"""Conditional simultaneous separation. No full-distribution convergence needed."""

from fractions import Fraction as F
from functools import lru_cache
from math import ceil

import numpy as np

from .strip_bound import LIMIT, PINS, ROOT, pinned, require, split

PIN = "0ce39b47ecf3ff91485301ba8f224d398423970c9e478c84db5487c9d277c7ba"


@lru_cache(maxsize=1)
def verify():
    doc = pinned(ROOT / "work/geodesic_correspondence/diameter/audit.json", PIN)
    clock = pinned(
        ROOT / "work/geodesic_correspondence/sourcefront/audit.json",
        PINS["sourcefront"],
    )
    total = F(sum(hi for _, hi in clock["guard"]["power"]), clock["scale"])
    A, B, M, width = map(F, (doc["A"], doc["B"], doc["stock"], doc["diameter"]))
    require(
        (A, B, M) == (F(635, 1000), F(139, 1000), F(20478, 10000)) and total < M,
        "nominal budget",
    )
    grid = np.zeros((2048, 512), dtype=np.int32)
    require(len(doc["leaves"]) == 572, "panel")
    slack = []
    for i, j, k, l, h, g, d in doc["leaves"]:
        require(0 <= i < j <= 2048 and 0 <= k < l <= 512, "bounds")
        grid[i:j, k:l] += 1
        a, b = F(k, 1024), F(l, 1024)
        # Independent 18-decimal directed computation at both class caps.
        u, v = split(min(LIMIT, b * j / 1000), min(LIMIT, (1 - a) * j / 1000))
        require(u <= F(h, 10**12) and v <= F(g, 10**12), "field")
        x, y = [(3 - 3 * t * t + 8 * t) / (5 * (1 + t * t)) for t in (u, v)]
        worst = y + max(a * (x - y), b * (x - y))
        require(ceil(worst * 10**9) <= d and F(d, 10**9) <= A + B * i / 1000, "affine")
        slack.append(A + B * i / 1000 - worst)
    require(np.all(grid == 1), "cover gaps or overlap")
    require(
        width == 2 * A + B * M and F(14, 9) - width == F(doc["margin"]) > 0, "two sides"
    )
    return width, min(slack), total


def screen(v1, v2, *, nominal_line, common_positive_subsequence):
    """v1,v2 exact signed limiting positions per walk of two simultaneous positive stocks."""
    if nominal_line is not True or common_positive_subsequence is not True:
        return "unresolved"
    if any(type(x) not in (F, int) for x in (v1, v2)):
        return "unresolved"
    return "exclude joint stocks" if abs(v1 - v2) > verify()[0] else "unresolved"


if __name__ == "__main__":
    print([float(x) for x in verify()])
