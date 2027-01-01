"""Retain the frozen scalar misses. Diagnose matched separations without changing their scores."""

import json

import numpy as np

from .outcomes import dual
from .plane import OUT, require, write


def read(name):
    return json.loads((OUT / (name + ".json")).read_text())["rows"]


def summarize(row):
    logs = row["logs"]
    outside = np.array([q["export"] for q in logs])
    gains = np.array([q["gains"] for q in logs])
    return {
        "initial": row["initial"],
        "slip": row["slip"],
        "mass_min": min(v["power"] for v in logs),
        "end": logs[-1],
        "peak_export": outside.max(axis=0).tolist(),
        "peak_gain": gains.max(axis=0).tolist(),
    }


def run():
    original = read("scalar_score")
    panel = read("late_export")
    signed = read("late_signed")
    require(len(panel) == 28 and len(signed) == 6, "coverage")
    results = []
    for side in (0, 24):
        old = next(r for r in original if r["name"] == f"pair_6144_{side}")
        require(not any(old["hits"]), "keep failure")
        branches = {
            f"{r['parent']}_{r['cut']}_{r['mode']}": summarize(r)
            for r in panel
            if r["side"] == side
        }
        tests = {
            r["mode"]: {"summary": summarize(r), "readers": r["readers"]}
            for r in signed
            if r["side"] == side
        }
        require(
            abs(tests["reset"]["summary"]["end"]["gains"][0] - old["end"]) < 1e-6,
            "replay",
        )
        ratios = {}
        for cut in (10, 13):
            for kind in ("raw", "reset"):

                def far(label, cut=cut, kind=kind, branches=branches):
                    return sum(branches[f"{label}_{cut}_{kind}"]["end"]["export"][5:7])

                ratios[f"{cut}_{kind}"] = far("pair") / far("sham")
        results.append(
            dual(
                "Frozen scalar gain below 100 at peak and endpoint",
                {
                    "name": old["name"],
                    "forecast": old["pred"],
                    "peak": old["peak"],
                    "end": old["end"],
                    "hits": old["hits"],
                },
                survivors=branches,
                collective=tests,
                exports={"pair_over_sham_outside128": ratios},
                returns=None,
                unresolved=[
                    "no infinite escape or permanent stability inference",
                    "local window endpoints depend on the cut",
                    "full pair radius 16 includes the other clock",
                ],
            )
        )
    write("late_review", {"rows": results})


if __name__ == "__main__":
    run()
