"""Retain invalid screens, selection effects, two-tick circulation and motion."""

import json

import numpy as np

from .plane import OUT, require, write


def run():
    data = json.loads((OUT / "cold_screen.json").read_text())["rows"]
    unique = {json.dumps([q["x"], q["y"]]): q for q in data}
    counts = []
    for model in ("negative", "positive", "free"):
        for phase in ("aligned", "random"):
            group = [q[model] for q in unique.values() if q["phase"] == phase]
            eligible = [q for q in group if q["guard"] < 0]
            counts.append(
                {
                    "mode": model,
                    "phase": phase,
                    "n": len(group),
                    "invalid": len(group) - len(eligible),
                    "center": sum(q["late"] >= 0.5 for q in eligible),
                    "mobile": sum(q["best"] >= 0.5 for q in eligible),
                }
            )
    print(counts)
    observations = []
    for q in json.loads((OUT / "cold_native.json").read_text())["rows"]:
        i = q["id"]
        ref = data[i][q["mode"]]
        r = q["result"]
        if r["minrail"] <= 0:
            require(ref["guard"] == r["stop"], "guard")
            continue
        require(r["class_error"] < 1e-10 and r["stop"] == 352, "active")
        c = np.array(ref["classes"]) / ref["total"]
        a = np.array(r["log"])
        require(abs(a[:, 1] + a[:, 8] + a[:, 9] - 1).max() < 1e-11, "leak")
        late = a[a[:, 0] >= 192]
        obs = {
            "id": i,
            "mode": q["mode"],
            "minimum": late.min(0).tolist(),
            "maximum": late.max(0).tolist(),
            "last": a[-1].tolist(),
            "classes": c.tolist(),
            "timing_cap": float(max(c[0] + c[2], c[1] + c[3])),
            "one_cap": float(max(c)),
        }
        print(
            q["mode"],
            i,
            np.round(late[:, [1, 2, 3, 5, 6]].min(0), 4),
            np.round(late[:, [1, 2, 3, 5, 6]].max(0), 4),
            np.round(a[-1, 8:10], 4),
        )
        observations.append(obs)
    write(
        "cold_review",
        {
            "starts": len(data),
            "unique": len(unique),
            "counts": counts,
            "observations": observations,
        },
    )


if __name__ == "__main__":
    run()
