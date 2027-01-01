"""Join original test, state, signed readback, local return and transport without rescoring."""

import json

import numpy as np

from .clock_archive import ARCH, OUT, require, write
from .outcomes import dual


def read(name):
    return json.loads((OUT / (name + ".json")).read_text())["rows"]


def summarize(row):
    with np.load(ARCH / (row["name"] + ".npz"), allow_pickle=False) as d:
        z = d["local"]
        t = d["t"]
        require(
            z.shape == (401, 7, 17)
            and np.array_equal(
                d["initial"][:, 6392 + row["side"] : 6409 + row["side"]], z[0]
            ),
            "window",
        )
    power = (z[:, 3:] ** 2).sum(1)
    stats = []
    for k in range(0, 384, 48):
        group = z[k : k + 48]
        p = power[k : k + 48]
        err = abs(group[:-16] - group[16:])
        center = group[0, 3:5, 8]
        stats.append(
            {
                "t": int(t[k]),
                "mass": float(p[0].sum()),
                "center": float(p[0] @ np.arange(-8, 9) / p[0].sum()),
                "angle": float(np.arctan2(center[1], center[0])),
                "return16": float(err.max()),
                "field": float(group[0, 2, 8]),
                "core_fraction": float(p[0, 8] / p[0].sum()),
            }
        )
    return {
        "name": row["name"],
        "windows": stats,
        "endpoint_local_power": float(power[-1].sum()),
        "endpoint_xy": z[-1, 3:5, 8].tolist(),
    }


def run():
    inputs = read("pair_windows")
    probes = read("survivor_read")
    require(len(inputs) == 60 and len(probes) == 72, "panel")
    features = {r["name"]: summarize(r) for r in inputs}
    reports = []
    for reset, records in enumerate([read("pair_removal"), read("pair_reset")]):
        for t in (0, 1792, 4096):
            for cut in (10, 13):
                out = []
                for side in (0, 24):

                    def lookup(parent, side=side, t=t, cut=cut, reset=reset):
                        return features[f"{parent}_{t}_{side}_{cut}_{reset}"]

                    def history(data, mode, side=side, t=t):
                        return np.array(
                            next(
                                r
                                for r in data
                                if r["t"] == t
                                and r["mode"] == mode
                                and r["side"] == side
                            )["trace"]
                        )

                    alone = history(records, "cut" + str(cut))
                    pair = history(read("pair_removal"), "full")
                    readers = [
                        p
                        for p in probes
                        if cut == 10
                        and (p["t"], p["side"], p["reset"]) == (t, side, reset)
                    ]
                    out.append(
                        {
                            "actual": lookup("pair"),
                            "sham": lookup("solo"),
                            "intact": features[f"pair_{t}_{side}_None_0"],
                            "gain": [float(alone[:, 1].max()), float(alone[-1, 1])],
                            "intact_gain": [
                                float(pair[:, 1].max()),
                                float(pair[-1, 1]),
                            ],
                            "readers": readers,
                            "trace": alone,
                            "full": pair,
                        }
                    )

                def collective(name, out=out):
                    l, r = [q[name] for q in out]
                    gap = 24 + r[:, 4] - l[:, 4]
                    return {
                        "gap": [float(gap.min()), float(gap.max()), float(gap[-1])],
                        "slip": float(r[-1, 5] - l[-1, 5]),
                    }

                result = {k: collective(k) for k in ("trace", "full")}
                export = [
                    {
                        "peak": float(q["trace"][:, 6].max()),
                        "end": float(q["trace"][-1, 6]),
                    }
                    for q in out
                ]
                for q in out:
                    del q["trace"], q["full"]
                score = {
                    name: [q["gain"][i] > q["intact_gain"][i] for q in out]
                    for i, name in enumerate(("peak", "end"))
                }
                reports.append(
                    dual(
                        "Does partner removal increase state sensitivity on each side?",
                        dict(t=t, cut=cut, reset=reset, **score),
                        survivors=out,
                        collective=result,
                        exports=export,
                        returns="local 16-tick residual only",
                        unresolved=[
                            "no asymptotic stability or global recurrence inference",
                            "cut 13 reader not tested",
                            "export is outside power, including cut debris",
                        ],
                    )
                )
    write("dual_clock", {"rows": reports})


if __name__ == "__main__":
    run()
