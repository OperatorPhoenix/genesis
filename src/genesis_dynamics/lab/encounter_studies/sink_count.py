"""Independent fixed-size samples. Support evolution is exact on the high/zero alphabet."""

import json
import math
from collections import Counter

import numpy as np

from .sink_time import OUT, require

N = 9955
COUNT = 4096
SEED = 531921
CUTOFF = 96


def trial(index):
    rng = np.random.default_rng([SEED, N, index])
    a = rng.integers(N, size=N)
    b = rng.integers(N - 1, size=N)
    b += b >= a
    # Each of eight codes equally likely. Two zero, three +.6, three -.6.
    # Signs of inputs and the single term cannot affect support.
    live = rng.integers(8, size=N) >= 2
    counts = [int(live.sum())]
    while counts[-1] and len(counts) <= CUTOFF:
        live = live[a] & live[b]
        counts.append(int(live.sum()))
    return {
        "index": index,
        "active": counts,
        "at5": counts[5] if len(counts) > 5 else 0,
        "T": len(counts) - 1 if counts[-1] == 0 else None,
    }


def run():
    rows = [trial(i) for i in range(COUNT)]
    y = np.array([r["at5"] for r in rows])
    hist = Counter(y.tolist())
    times = Counter(str(r["T"]) for r in rows)
    p = N * 0.75**32
    model = [math.exp(-p) * p**k / math.factorial(k) for k in range(max(hist) + 1)]
    tv = 0.5 * (
        sum(abs(hist[k] / COUNT - v) for k, v in enumerate(model)) + 1 - sum(model)
    )
    require(
        hist[0] == sum(r["T"] is not None and r["T"] <= 5 for r in rows),
        "absorbing zero",
    )
    summary = {
        "n": N,
        "draws": COUNT,
        "seed": SEED,
        "cutoff": CUTOFF,
        "tick5": dict(sorted(hist.items())),
        "T": dict(times),
        "mean": y.mean(),
        "variance": y.var(ddof=1),
        "by5": hist[0] / COUNT,
        "forecast_mean": p,
        "forecast_by5": model[0],
        "empirical_tv": tv,
        "poisson_mass": model,
    }
    print(summary)
    (OUT / "sink_count.json").write_text(json.dumps({"summary": summary, "rows": rows}))


if __name__ == "__main__":
    run()
