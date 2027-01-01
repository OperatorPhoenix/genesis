"""Exact finite binary tree optima, uniform independent strings, block answers."""

import json
from fractions import Fraction as F
from math import comb, log2, sqrt

import numpy as np

from .sign_gate import OUT, require


def score(loss, n):
    return str(4 - 8 * F(int(loss), n * 4**n))


def check(n):
    m = 1 << n
    words = np.arange(m)
    signs = 1 - 2 * ((words[:, None] >> np.arange(n)) & 1)
    dist = (n - signs @ signs.T) // 2
    # First reconstruction center translated to zero by cube symmetry.
    costs = np.minimum(dist[:, 0, None], dist).sum(0) * (m // 2)
    gain = F(sum(comb(n, k) * abs(n - 2 * k) for k in range(n + 1)), m)
    best = costs.min()
    require(
        score(best, n) == str(2 + 2 * gain / n) and costs[-1] == best, "two centers"
    )
    out = {
        "one": score(best, n),
        "optimal_distances": sorted(set(dist[0, costs == best].tolist())),
    }
    if n > 4:
        return out
    # Enumerate every first split, including constant splits.
    branches = (np.arange(1 << m)[:, None] >> words) & 1
    minority = (branches.sum(axis=1, keepdims=True) - abs(branches @ signs)) // 2

    def total(x):
        return x + x[::-1]

    first = total(minority.sum(1)) * (m // 2)
    require(first.min() == best, "all partitions")
    # If second speaker switches, its remaining side is an intact cube.
    # Enumerate response partitions by distinct vectors of minority costs.
    replies = np.unique(total(minority), axis=0)
    switch = (minority @ replies.T).min(1)
    # If original speaker continues, allow any pair of centers per branch.
    a, b = np.triu_indices(m)
    local = np.minimum(dist[:, a], dist[:, b])
    same = np.empty_like(switch)
    for start in range(0, len(same), 1024):
        chunk = branches[start : start + 1024]
        same[start : start + len(chunk)] = (chunk @ local).min(1) * (m // 2)
    for name, loss in (
        ("one_way", same),
        ("alternating", switch),
        ("interactive", np.minimum(same, switch)),
    ):
        values = total(loss)
        out[name] = {
            "score": score(values.min(), n),
            "lost": int(values.min()),
            "first_subset_mask": int(values.argmin()),
        }
    return out


def run():
    r = sqrt((1 - 1 / sqrt(2)) / 2)

    def price(p):
        return 1 + p * log2(p) + (1 - p) * log2(1 - p)

    out = {
        "blocks": {n: check(n) for n in range(1, 9)},
        "target": {
            "joint": 2 * price(r),
            "one_way": price(2 * r * r),
            "online": sqrt(2) - 1,
            "concavity_check": log2((1 - r) / r) / r,
        },
    }
    (OUT / "bit_budget.json").write_text(json.dumps(out, indent=2))
    print(out)


if __name__ == "__main__":
    run()
