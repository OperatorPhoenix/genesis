"""Frozen early body reconstruction. Never fit a sign to later observations."""

import json

import numpy as np

from .body_panel import BODY, ORDER, OUT, J, M, launches, replay, require, rule
from .fabric_freeze import ROOT, pinned
from .plane import write

D = ROOT / "work/geodesic_correspondence/inside"
EARLY = "1d3536097e10e902b33c4fb25d04753c7d137c2ac1d7ed5da391ccfc738134dc"
PIN = "25603ee516364a0b4343c35a4ee0755728231af2e285980c599a9c5e336d846b"
LIMIT = {"z": 1e-9, "p": 1e-9, "far": 1e-10, "power": 1e-10, "moment": 1e-8}


def score(x, y, k):
    require(x.shape == y.shape and np.isfinite(y).all(), "shape")
    err = abs(x - y)
    return {
        label: {
            "total": e.size,
            "passed": int((e <= LIMIT[k]).sum()),
            "worst": float(e.max()),
        }
        for label, e in (
            [("all", err)] if k == "z" else [("all", err), ("future", err[4:])]
        )
    }


def observe(a, d):
    j = d * J - 16
    p = (a[:81] ** 2).sum(1)
    return {
        "p": a[:80, int(d < 0), M + d * 16],
        "far": p[:, M + d * np.array([24, 32, 40])],
        "power": p[:, j > 0].sum(1),
        "moment": p @ np.maximum(0, j),
    }


def run():
    early = pinned(D / "early.json", EARLY)["rows"]
    f = pinned(D / "audit.json", PIN)["rows"]
    pred = {r["id"]: r for r in f}
    ids = json.loads(ORDER.read_text())
    require(len(pred) == len(f) == len(early) == len(set(ids)) == 8, "coverage")
    steppers = {k: rule(2 * M, k)[1] for k in ("base", "turn", "emit")}
    archive = {}
    reports = []
    with np.load(ORDER.with_name("body_signed.npz"), allow_pickle=False) as saved:
        for src, (key, (name, v)) in zip(
            early, sorted(zip(ids, launches(), strict=True)), strict=True
        ):
            frames = []
            a, p, refs, checks = replay(steppers["base"], v, frames)
            require(
                src
                == {
                    "id": key,
                    "n": p[:4].tolist(),
                    "r": refs[0, 1].tolist(),
                    "h": refs[0, 0].tolist(),
                    "s": ((v[BODY, 8] - v[BODY, 9]) / 2).tolist(),
                },
                "early slice",
            )
            archive[key] = np.array(frames)
            archive[key + "_wave"] = a[:81]
            z = a[0][:, BODY]
            require(np.array_equal(z, saved[key]), "launch")
            q = pred[key]
            y = np.array(q["z"])
            signs = np.array(
                [
                    min((1, -1), key=lambda s: abs(z[:, i::2] - s * y[:, i::2]).max())
                    for i in (0, 1)
                ]
            )
            grade = {"z": score(z, y * signs[J[BODY] % 2], "z")}
            truth = {}
            feedback = {}
            controls = {
                k: replay(st, v)[0] for k, st in steppers.items() if k != "base"
            }
            for side, d in (("L", -1), ("R", 1)):
                obs = observe(a, d)
                truth[side] = {k: x.tolist() for k, x in obs.items()}
                for k, x in obs.items():
                    u = np.array(q[side][k])
                    if k == "p":
                        u = u * signs[np.arange(80) % 2]
                    grade[side + k] = score(x, u, k)
                feedback[side] = {}
                for cut, signal in controls.items():
                    alt = observe(signal, d)
                    feedback[side][cut] = {
                        "endpoint": float(alt["power"][-1]),
                        "deviation": {k: score(x, alt[k], k) for k, x in obs.items()},
                    }
            reports.append(
                {
                    "id": key,
                    "name": name,
                    "signs": signs.tolist(),
                    "checks": checks,
                    "grade": grade,
                    "truth": truth,
                    "feedback": feedback,
                }
            )
            print(
                key,
                name,
                checks["exterior_h"],
                [truth[k]["power"][-1] for k in ("L", "R")],
                sum(g["all"]["total"] - g["all"]["passed"] for g in grade.values()),
                flush=True,
            )
    np.savez_compressed(OUT / "body_frames.npz", **archive)
    write(
        "body_score", {"rows": reports, "early": EARLY, "freeze": PIN, "limits": LIMIT}
    )


if __name__ == "__main__":
    run()
