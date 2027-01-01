"""Compare fixed representatives at observable grains. Holdouts never used for fitting."""

import json

import numpy as np

from ..runtime import require
from .audit import write
from .coast import build
from .nextscan import m, step
from .screen import OUT
from .second import outcome


def bias():
    _, st = build(512, False)
    z = np.zeros((512, 2))
    z[252:254, 0] = [0.8, 0.01]
    z[:, 1] = step(st, z)[:, 1]
    pair = z + np.roll(z[::-1], 1, axis=0)
    for _ in range(800):
        z = step(st, z)
        pair = step(st, pair)
    a = int(np.argmax((z * z).sum(1))) - 252
    b = int(np.argmax((pair[:256] ** 2).sum(1))) - 252
    require(a > 0 > b, "bias")
    return [a, b]


def main():
    data = json.loads((OUT / "second.json").read_text())
    checks = json.loads((OUT / "second_decimal.json").read_text())
    _, st = m.build(181)

    def roll(z):
        h = [z]
        for _ in range(data["h"]):
            h.append(step(st, h[-1]))
        return np.array(h)

    results = []
    for scene in data["tests"]:
        k, d = scene["k"], scene["d"]
        t, j, c, _ = scene["peak"]
        stack = []
        for i, tr in enumerate(scene["trials"]):
            z = np.zeros((181, 4))
            z[90:92] = tr["tip"]
            z[90 + d : 92 + d] = scene["partner"]
            y = roll(z)
            stack.append(y)
            require(outcome(y) == tr["outcome"], "local replay")
            if i < 6:
                check = next(
                    ch for ch in checks if ch["q"] == tr["launch"] and ch["k"] == k
                )
                require(
                    check["sites_match"]
                    and abs(float(check["sample"]) - y[t, 90 + j, c]) < 1e-11,
                    "decimal validation",
                )
            errors = {}
            for digits in ("mask", 8, 9, 10, 11, 12, 14):
                q = np.sign(z) * m.AMP if digits == "mask" else np.round(z, digits)
                pred = roll(q)
                errors[digits] = {
                    "residual": float(abs(pred - y).max()),
                    "support": bool(np.array_equal(np.sign(pred), np.sign(y))),
                }
            null = roll(np.where(np.arange(181)[:, None] < 90 + d, z, 0)) + roll(
                np.where(np.arange(181)[:, None] >= 90 + d, z, 0)
            )
            results.append(
                {
                    "k": k,
                    "d": d,
                    "index": i,
                    "held": i in (4, 5) or k in (7, 17),
                    "errors": errors,
                    "free_error": float(abs(null - y).max()),
                }
            )
        group = np.array(stack)
        for digits in (8, 9):
            q = np.round(group[:6], digits)
            require(np.ptp(q[:, 0], axis=0).max() == 0, "coarse input")
            scene[str(digits)] = next(
                (i for i in range(1, len(q)) if np.ptp(q[:, i], axis=0).max()), None
            )
        scene["peak_held"] = float(np.ptp(group[4:6], axis=0).max())
    report = {
        "rows": results,
        "bias": bias(),
        "splits": [[s["k"], s["8"], s["9"], s["peak_held"]] for s in data["tests"]],
    }
    write("predict", report)
    print(report["splits"], report["bias"])
    for k in results[0]["errors"]:
        print(
            k,
            sum(r["errors"][k]["support"] for r in results),
            max(r["errors"][k]["residual"] for r in results),
        )


if __name__ == "__main__":
    main()
