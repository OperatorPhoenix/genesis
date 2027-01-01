"""Synthetic prefix comparisons. Fixed devices, ratio refitted over all prefixes."""

import numpy as np

from .audit import require, write


def fit(x, y):
    # Closed intervals for |x-alpha*y|<=1. Distinct rationals differ by
    # at least 1/max(y)^2, safely above binary64 resolution here.
    lo, hi = np.sort((x - 1) / y), np.sort((x + 1) / y)
    require(y.min() > 0 and y.max() <= 2**20 and hi[-1] < 8, "interval resolution")
    live = np.arange(1, len(x) + 1) - np.searchsorted(hi, lo, side="left")
    a = lo[np.argmax(live)]
    j = np.flatnonzero((x - 1) / y == a)[0]
    u, v = x[j] - 1, y[j]
    n = np.count_nonzero(abs(x * v - y * u) <= v)
    require(n == live.max(), "exact winning slope")
    return {
        "best": [u, v],
        "hits": n,
        "fraction": n / len(x),
        "endpoint_ratio": x[-1] / y[-1],
        "endpoint_hits": np.count_nonzero(abs(x * y[-1] - y * x[-1]) <= y[-1]),
        "fixed_one_hits": np.count_nonzero(abs(x - y) <= 1),
        "totals": [x[-1], y[-1]],
    }


def trial(seed):
    n = 2**18
    t = np.arange(1, n + 1, dtype=np.int64)
    r = np.random.default_rng(seed)
    a, b = r.random((2, n)) < np.sqrt(2) / 4
    x, y = t + a.cumsum(), t + b.cumsum()
    # Three and five states count 4/3 and 6/5 with fixed starting phases.
    cases = {
        "periodic_3_5": (t + t // 3, t + t // 5),
        "telescoping_2_2": (t + a, t + b),
        "independent_1_1": (x, y),
        "shared_1_1": (x, x),
        "one_random_1_1": (x, t),
    }
    rows = {}
    for name, (left, right) in cases.items():
        rows[name] = {}
        for m in [4096, 65536, n]:
            row = fit(left[:m], right[:m])
            if name == "periodic_3_5":
                row["fixed_ten_ninths_hits"] = np.count_nonzero(
                    abs(9 * left[:m] - 10 * right[:m]) <= 9
                )
            if name in ("shared_1_1", "telescoping_2_2"):
                require(row["fixed_one_hits"] == m, "unit comparator")
            rows[name][m] = row
    return {"seed": seed, "results": rows}


def main():
    data = {
        "scope": "Two synthetic PCG64 trials, no inference of asymptotic frequency or mixing. Shared tape deliberately violates independence.",
        "input": "Independent Bernoulli sqrt(2)/4 except shared. Start phases and prior bits zero.",
        "counts": "periodic t+floor(t/q), telescoping t+bit_t, random t+sum bits. Every prefix, tolerance one, positive ratios.",
        "trials": [trial(s) for s in (17441, 17442)],
    }
    for trial_data in data["trials"]:
        for k, v in trial_data["results"].items():
            print(k, [round(float(w["fraction"]), 6) for w in v.values()])
    write("paired_counts", data)


if __name__ == "__main__":
    main()
