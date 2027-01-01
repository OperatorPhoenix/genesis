"""Free diagnostic on the reader alone. Keep field exposure and signal/power norms apart."""

import json

import numpy as np

from .compact_read import F, direct, drift, inverse
from .flash_offset import T, require, transport, write
from .plane import OUT


def check_exact():
    f = T * F(101, 2500)
    q = np.full((2, 2, 11), F(0), object)
    q[0, :, 5] = [2 + f, 1 - 2 * f]
    q[1, :, 5] = [2 - f, 1 + 2 * f]
    norm = 5 * (1 + f * f)
    stats = [[*direct(z)[:2] / norm, drift(z)] for z in (*q, inverse(q[1]))]
    require(stats[0] == stats[1] == stats[2], "same invariants")
    require(((q[0] - q[1]) ** 2).sum() / norm == 4 * f * f / (1 + f * f), "distance")
    next_power = [(transport(z) ** 2).sum(axis=0) for z in q]
    shift = sum((j - 5) * (x - y) for j, (x, y) in enumerate(zip(*next_power))) / norm
    require(shift == 16 * f / (5 * (1 + f * f)), "A4 shift")
    return list(map(str, stats[0]))


def run():
    data = json.loads((OUT / "flash_offset.json").read_text())
    results = []
    for world in data["rows"]:
        sign = -1 if world["mirror"] else 1
        rows = world["rows"]
        require([r["t"] for r in rows] == list(range(2, 1025, 2)), "frames")
        a, b = [np.array([r[k] for r in rows]) for k in ("native", "free")]
        inv = np.array(
            [world["initial"]] + [r["invariants"] for r in rows if "invariants" in r]
        )
        errors = np.max(abs(inv - inv[0, 0]), axis=(0, 1))
        result = {
            "mirror": world["mirror"],
            "invariant_errors": errors.tolist(),
            "wave_error": max(r["wave_error"] for r in rows),
            "native_free": np.max(abs(a - b), axis=0).tolist(),
            "A4": a[1, 0],
            "A1024": a[-1].tolist(),
            "free1024": b[-1].tolist(),
            "last128_mean": float(a[-128:, 0].mean()),
            "free_last128_mean": float(b[-128:, 0].mean()),
            "power_norm_range": [float(a[:, 2].min()), float(a[:, 2].max())],
            "distance_error": float(abs(a[:, 1] - data["distance"]).max()),
        }
        print(result)
        require(
            abs(a[1, 0] - sign * data["first"]) < 1e-11
            and result["wave_error"] < 1e-10
            and result["distance_error"] < 1e-10,
            "transient checks",
        )
        results.append(result)
    require(len(results) == 2, "mirror")
    write(
        "offset_review",
        {"exact": check_exact(), "target": data["limit"], "rows": results},
    )


if __name__ == "__main__":
    run()
