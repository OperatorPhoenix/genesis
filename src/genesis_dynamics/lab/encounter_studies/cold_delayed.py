"""Same eight competition draws, initial field in bank two only."""

import json
from hashlib import sha256

import numpy as np

from .audit import OUT
from .cold_contest import BOX, build, trial, write


def main():
    g, initial, step, info = build()
    parent = (OUT / "cold_contest.json").read_bytes()
    original = json.loads(parent)
    cases = []
    for seed in range(99810, 99818):
        X = np.random.default_rng(seed).uniform(0.1, 1, (*BOX, 7, 8))
        digest = sha256(X.tobytes()).hexdigest()
        if (
            digest != original["cases"][seed - 99810]["sha256"]
            or info["sha"] != original["sha"]
        ):
            raise ValueError("different layout")
        initial[..., g.x] = X
        print(seed, flush=True)
        runs = [
            trial(g, initial, step, k, bank=2) for k in ("bright", "opposite", "blank")
        ]
        cases.append({"seed": seed, "sha256": digest, "runs": runs})
    write(
        "cold_delayed",
        dict(
            **info,
            initial_panel=sha256(parent).hexdigest(),
            cases=cases,
            scope="Same eight iid draws and graph. Bank 2 contrast instead of 0 at launch only; other controls as in initial panel. Through tick 60.",
        ),
    )


if __name__ == "__main__":
    main()
