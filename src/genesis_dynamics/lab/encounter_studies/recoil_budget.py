"""Matched finite velocity diagnostic. No assumption of a conserved mechanical momentum."""

import json

import numpy as np

from .plane import OUT, require, write


def run():
    raw = json.loads((OUT / "gap_recoil.json").read_text())
    base, *runs = raw["runs"]
    require(len(runs) == 4 and raw["seed"] < 1e-12, "launch")
    results = []
    for quiet, gap in zip(runs[:2], runs[2:], strict=True):
        require(
            quiet["quiet"]
            and not gap["quiet"]
            and gap["e"] == quiet["e"]
            and gap["edge"] == 0
            and max(gap["native"]) < 1e-12,
            "matched",
        )
        rows = []
        for b, q, g in zip(base["logs"], quiet["logs"], gap["logs"], strict=True):
            v, w, s, z = map(np.array, (g["probe"], q["probe"], g["src"], b["src"]))
            require(abs(v[0] / w[0] - 1) < 1e-9 and abs(s[0] - z[0]) < 1e-10, "power")

            def fractions(x):
                return [x[3] / x[0], 1 - (x[3] + x[4]) / x[0], x[4] / x[0]]

            dv = v[1] - w[1]
            ext = np.array(g["split"]) - q["split"]
            rows.append(
                {
                    "t": g["t"],
                    "gap": fractions(v),
                    "quiet": fractions(w),
                    "velocities": [v[1] / v[0], w[1] / w[0]],
                    "probe_delta": dv,
                    "interior": ext[1],
                    "cross": dv - ext.sum(),
                    "source_delta": s[1] - z[1],
                    "source_offset": s[2] / s[0] - z[2] / z[0],
                    "source_exterior": (s[3:] - z[3:]).tolist(),
                    "absolute_outside48": s[5] + s[6],
                }
            )
        end = rows[-1]
        require(
            end["gap"][0] - end["quiet"][0] > 0.05 and end["probe_delta"] < 0,
            "scattering",
        )
        print(gap["e"], end)
        results.append({"e": gap["e"], "rows": rows})
    write("recoil_budget", {"results": results})


if __name__ == "__main__":
    run()
