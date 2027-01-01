"""Selected follow-up, not a held-out confirmation."""

import json

import numpy as np

from .pair_clocks import require, trial, write
from .plane import OUT


def run():
    first = json.loads((OUT / "pair_clocks.json").read_text())["rows"]

    def outcome(row):
        if "failed" in row:
            return "inactive"
        h = np.array(row["history"])
        x = h[-1]
        if x[5] > 0.5 * x[1]:
            return "central"
        if (
            x[3] - x[2] >= 6
            and min(x[7:9]) > 0.15
            and min(x[4], x[1] - x[4]) > 1
            and x[5] < 0.1 * x[1]
        ):
            return "two peaks"
        return "other"

    panel = [
        {
            "d": r["d"],
            "t": r["t"],
            "kind": outcome(r),
            "gain": r["history"][-1][-2],
            "out": r["history"][-1][6],
        }
        for r in first
        if r["d"]
    ]
    winner = min(
        (r for r in panel if r["kind"] == "two peaks"), key=lambda r: r["gain"]
    )
    d, t = winner["d"], winner["t"]
    rows = []
    for gap, phase, side in ((0, 0, 0), (d, t, 0), (d, t, d), (48, t, 0)):
        z = trial(gap, phase, 6144, side=side)
        print(gap, phase, side, z["history"][-1], flush=True)
        rows.append(z)
    for gap, phase in ((d, t), (9, 0), (18, 1)):
        z = trial(gap, phase, reverse=True)
        q = next(r for r in first if r["d"] == gap and r["t"] == phase)
        # At odd gaps there is no shared midpoint. At even gaps reflected
        # half-plane tie allocation follows the oriented coordinate.
        delta = abs(np.array(q["history"]) - np.array(z["history"]))
        print("mirror", gap, delta.max(0), flush=True)
        require(delta[:, [1, 4, 5, 6, 7, 8, 10]].max() < 1e-8, "mirror")
        rows.append(z)
    write("clock_challenge", {"panel": panel, "winner": winner, "rows": rows})


if __name__ == "__main__":
    run()
