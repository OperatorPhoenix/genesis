"""Retrospective half-line brackets from archived windows. No assumption on the unobserved tail."""

import hashlib
import json

from .plane import OUT, require, write


def bracket(r):
    mass = r["left"]
    lo = list(r["wide"]["classes"])
    require(r["best"] + 32 < 0 and r["fixed"] + 8 < 0, "left support")
    disjoint = abs(r["fixed"] - r["best"]) > 40
    if disjoint:
        lo = [x + y for x, y in zip(lo, r["ray"]["classes"], strict=True)]
    require(min(lo) >= 0 and sum(lo) <= mass + 1e-12, "stock")
    return {
        "m": r["m"],
        "left": mass,
        "extra_window": disjoint,
        "intervals": [[lo[i], mass - lo[1 - i]] for i in (0, 1)],
    }


def run():
    data = (OUT / "front_return.json").read_bytes()
    rows = [bracket(r) for r in json.loads(data)["rows"]]
    require([r["m"] for r in rows] == list(range(100, 4096, 5)), "sampling")
    upper = [max(r["intervals"][i][1] for r in rows) for i in (0, 1)]
    total = max(r["left"] for r in rows)
    write(
        "front_stock",
        {
            "scope": "finite reduced samples only",
            "source": hashlib.sha256(data).hexdigest(),
            "rows": rows,
            "upper": upper,
            "total": total,
        },
    )
    print(upper, total, rows[-1])


if __name__ == "__main__":
    run()
