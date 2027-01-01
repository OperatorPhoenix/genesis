"""Frozen two-port recovery against native radiation. One sign per time parity."""

import numpy as np

from .fabric_freeze import ROOT, pinned
from .plane import write
from .two_port import OUT, M, panel, require

PANEL = "685541f9cb7d95c7dfe41eee8eebfc66681348b6214f1d93bfcdceca2da37441"
FREEZE = "94030cf823f3849e5e65261c0df022732224ece8812bda12c76c945951ced347"
LIMIT = {"p": 1e-10, "far": 1e-13, "power": 1e-13, "moment": 1e-11}


def align(x, y):
    signs = []
    z = y.copy()
    for i in (0, 1):
        sign = min((1, -1), key=lambda s: abs(x[i::2] - s * y[i::2]).max())
        signs.append(sign)
        z[i::2] *= sign
    return signs, z


def measure(a, pred):
    p = (a[:, :, M + 1 :] ** 2).sum(1)
    truth = {
        "p": a[:80, 0, M],
        "far": p[:81, [7, 15, 23]],
        "power": p[:81].sum(1),
        "moment": p[:81] @ np.arange(1, M),
    }
    score = {}
    for k, x in truth.items():
        y = np.array(pred[k], float)
        require(x.shape == y.shape and np.isfinite(y).all(), "forecast")
        if k == "p":
            signs, y = align(x, y)
        err = abs(y - x)
        score[k] = {
            "passed": int((err <= LIMIT[k]).sum()),
            "total": x.size,
            "worst": float(err.max()),
        }
    return truth, score, signs


def run():
    f = pinned(ROOT / "work/geodesic_correspondence/twoport/audit.json", FREEZE)["rows"]
    base = pinned(OUT / "two_port_inputs.json", PANEL)["rows"]
    pred = {r["id"]: r for r in f}
    require(len(pred) == len(f) == len(base) == 8, "coverage")
    rows = []
    for src, (key, name, a, checks) in zip(base, panel(), strict=True):
        p = (a[:, :, M + 1 :] ** 2).sum(1)
        require(
            key == src["id"] and np.array_equal(p[:, :2].T, [src["s1"], src["s2"]]),
            "inputs",
        )
        scope = "invalid" if checks["hmax"] else "dark" if name == "dark" else "quiet"
        truth, score, signs = measure(a, pred[key])
        print(
            key,
            scope,
            [(v["passed"], "{:.3g}".format(v["worst"])) for v in score.values()],
            flush=True,
        )
        rows.append(
            {
                "id": key,
                "name": name,
                "scope": scope,
                "checks": checks,
                "score": score,
                "signs": signs,
                "truth": {k: v.tolist() for k, v in truth.items()},
            }
        )
    write(
        "two_port_score",
        {"rows": rows, "limits": LIMIT, "panel": PANEL, "freeze": FREEZE},
    )


if __name__ == "__main__":
    run()
