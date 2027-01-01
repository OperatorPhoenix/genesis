"""Exact compact-class bilinears plus measured slopes without extrapolation."""

import json

import numpy as np

from .flash_rank import OUT, F, T, blank, require, totals, transport, write


def coeff(z):
    left, right = np.roll(z, 1, 1), np.roll(z, -1, 1)
    grad = F(3, 10) * (right - left)
    time = transport(z) - F(3, 10) * (right + left)
    # Full even-offset kernel restricted to the compact occupied stencil.
    lo, hi = np.flatnonzero((abs(z) > 0).any(axis=0))[[0, -1]]
    require(lo >= 2 and hi < z.shape[1] - 2, "margin")
    p = F(0)
    for i in range(lo - 1, hi + 2):
        for j in range(lo - 1, hi + 2):
            if (i - j) % 2 == 0:
                p -= (
                    F(5, 4)
                    * F(1, 9) ** (abs(int(i - j)) // 2)
                    * (time[:, i] @ grad[:, j])
                )
    return p / totals(z)[0]


def exact_null():
    a, b = blank(), blank()
    a[:, 32] = [3 * F(51, 50), -F(51, 50)]
    b[0, 31], b[1, 33] = 3 * F(9, 10), F(9, 10)
    for z in (a, b, a + b):
        require(coeff(z) == totals(z)[2] == 0, "zero inputs")
    y = transport(a + b)
    require(list(y[:, 32]) == [F(9, 10), F(27, 10)], "gather")
    h = F(101, 2500) * T
    c, sn = (1 - h * h) / (1 + h * h), -2 * h / (1 + h * h)
    y[:, 32] = [[c, -sn], [sn, c]] @ y[:, 32]
    expected = -2 * c * sn / 3 * F(81, 100) / (F(51, 50) ** 2 + F(81, 100))
    delta = (totals(y) - totals(a + b)) / 10
    require(coeff(y) == expected and not delta[:2].any() and delta[2] > 0, "jump")
    return {"v": str(expected), "delta": list(map(str, delta))}


def slope(x):
    a = np.arange(len(x))
    a = a - a.mean()
    return float((a @ x) / (a @ a))


def run():
    ref = exact_null()
    data = json.loads((OUT / "flash_null.json").read_text())
    result = {}
    target = float(F(ref["v"]))
    require(abs(target - data["predicted"]) < 1e-20, "target")
    for side, sigma in (("direct", 1), ("reverse", -1)):
        a, b = [data["rows"][k][side] for k in ("base", "turn")]
        require(
            len(a["events"]) == 1
            and a["events"][0][:2] == [1, 1]
            and a["events"] == b["events"]
            and min(a["guard"], b["guard"]) > 0,
            "field",
        )
        for trial in (a, b):
            first = trial["logs"][0]
            require(max(abs(np.array(first[1:4] + first[7:]))) < 1e-12, "initial")
        diff = np.array(
            [x[1] - y[1] for x, y in zip(a["logs"], b["logs"], strict=True)]
        )
        ca, cb = [np.array(q["centroids"])[1:] for q in (a, b)]
        gap = ca - cb
        jump = np.array(a["logs"][1][6:8]) - np.array(b["logs"][1][6:8])
        record = {
            "active": slope(ca),
            "disabled": slope(cb),
            "gap": slope(gap),
            "endpoint": float((gap[-1] - gap[0]) / 511),
            "displacement": float(gap[-1]),
            "error": float(abs(diff[1:] - sigma * target).max()),
            "first": float(diff[1]),
            "jump": jump.tolist(),
        }
        print(side, record, flush=True)
        result[side] = record
    write("null_review", {"exact": ref, "observed": result})


if __name__ == "__main__":
    run()
