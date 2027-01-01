"""Compare all conditional substitutions. A graft probes dependence, not formation."""

import json
from itertools import product

import numpy as np

from .outcomes import dual
from .plane import OUT, require, write


def read(name):
    return json.loads((OUT / (name + ".json")).read_text())["rows"]


def describe(row):
    with np.load(
        OUT / f"graft_{row['t']}_{row['side']}_{row['key']}.npz", allow_pickle=False
    ) as data:
        z = data["local"]
        times = data["t"]
    win = []
    for i in range(0, 384, 48):
        q = z[i : i + 48]
        p = (q[:, 3:] ** 2).sum(1)
        err = abs(q[:-16] - q[16:])
        win.append(
            {
                "t": int(times[i]),
                "power": float(p[0].sum()),
                "peak": float(p[0].max()),
                "center_xy": q[0, 3:5, 8].tolist(),
                "field": float(q[0, 2, 8]),
                "radii": q[0, :2, 8].tolist(),
                "residual16": float(err.max()),
            }
        )
    trace = row["trace"]
    flux = np.sum([x["net"] for x in trace], axis=1)
    return {
        "windows": win,
        "peak": row["peak"],
        "end": row["end"],
        "slip": row["slip"],
        "mass_min": min(x["local"] for x in trace),
        "mass_end": trace[-1]["local"],
        "center": trace[-1]["center"],
        "export_peak": flux.max(0).tolist(),
        "export_end": flux[-1].tolist(),
        "net128": float(flux[-1, 2]),
        "outside": trace[-1]["outside"],
        "radius_floor": row["min_sample_r"],
    }


def contrasts(group):
    result = {}
    for i, name in enumerate(("signal", "field", "radii")):
        pairs = []
        for label in group:
            if label[i] == "1":
                continue
            other = label[:i] + "1" + label[i + 1 :]
            a, b = group[label], group[other]
            pairs.append(
                {
                    "keys": [label, other],
                    "gain_ratio": b["peak"] / a["peak"],
                    "phase_change": b["slip"] - a["slip"],
                    "net_change": b["net128"] - a["net128"],
                }
            )
        result[name] = pairs
    return result


def run():
    data = read("survivor_graft")
    require(len(data) == 32, "complete factorial")
    reports = []
    for t, side in product((6144, 1792), (0, 24)):
        group = {
            r["key"]: describe(r) for r in data if r["t"] == t and r["side"] == side
        }
        require(len(group) == 8, "all grafts")
        if t == 6144:
            originals = [
                r for r in read("scalar_score") if r["name"].endswith(f"_{t}_{side}")
            ]
            score = {
                r["name"]: {
                    "pred": r["pred"],
                    "hits": r["hits"],
                    "peak": r["peak"],
                    "end": r["end"],
                }
                for r in originals
            }
            target = "frozen peak and endpoint gain below 100 from center power"
            for r in originals:
                q = group["111" if r["name"].startswith("pair") else "000"]
                require(
                    abs(q["end"] - r["end"]) < 1e-6
                    and abs(q["peak"] - r["peak"]) < 1e-6,
                    "holdout controls",
                )
        else:
            old = next(
                r
                for r in read("pair_reset")
                if r["side"] == side and r["t"] == t and r["mode"] == "cut10"
            )
            target = "earlier calibration gain, no blind score"
            gains = [x[1] for x in old["trace"]]
            score = {"peak": max(gains), "end": gains[-1]}
            require(abs(group["111"]["end"] - gains[-1]) < 1e-5, "calibration")
        reports.append(
            dual(
                target,
                {"t": t, "side": side, "controls": score},
                survivors=group,
                collective=contrasts(group),
                exports="signed net through radii 16,48,128 normalized A power",
                returns="16-tick local residuals in sampled windows",
                unresolved=[
                    "phase increments unwrapped on 128-tick section",
                    "grafts are diagnostic only",
                    "no permanent escape or survival conclusion",
                ],
            )
        )
    write("graft_review", {"order": "signal,h,radii; 1 paired 0 sham", "rows": reports})


if __name__ == "__main__":
    run()
