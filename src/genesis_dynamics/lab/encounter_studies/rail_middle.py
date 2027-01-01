"""Extra first contacts selected by incident phase, including the uniform mode."""

import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

from . import rail_spatial
from .rail_spatial import OUT, SH, C, Reciprocal, require, run, wave, write

original = rail_spatial.record


def stable_record(x, r):
    row = original(x, r)

    # Evaluate the scalar quadratic by differences to avoid cancellation at the wall.
    def total(z):
        e = wave.energy(z)
        f, g = z[..., 2], z[..., 5]
        hf = ((f - g) ** 2).sum() + sum(
            ((f - np.roll(f, 1, i)) * (g - np.roll(g, 1, i))).sum() for i in range(3)
        ) / 4
        return float(e["hz"] + e["interaction"] + hf)

    z = x.astype(np.longdouble)
    row["direct_H"] = row["H"]
    row["H"] = total(z)
    row["H_nonmean"] = row["H"] - 64 * total(z.mean((0, 1, 2), keepdims=True))
    return row


def main():
    spatial = json.loads((OUT / "rail_spatial.json").read_bytes())
    noise = np.array(spatial["noise"])
    seed = next(c for c in spatial["cases"] if c["n"] == 200000 and c["target"] == 0.5)
    cases = []
    with (
        TemporaryDirectory() as tmp,
        patch.object(wave, "SH", SH),
        patch.object(rail_spatial, "record", stable_record),
    ):
        g = Reciprocal()
        step, graph = g.compile()
        src = Path(tmp) / "approach.c"
        src.write_text(C, encoding="ascii")
        exe = src.with_suffix(".exe")
        subprocess.run(
            ["gcc", "-O2", "-ffp-contract=off", str(src), "-o", str(exe)], check=True
        )
        for perturbed in (False, True):
            base = seed["mean_phase"] if perturbed else 0.5
            for goal in (0.65, 0.675):
                t = {
                    "n": 200000,
                    "phase": goal,
                    "r": seed["r"] * (1 + (goal - base) / 200000),
                }
                case = run(exe, g, step, t, noise * int(perturbed))
                case["perturbed"] = perturbed
                require(
                    abs(case["mean_phase"] - goal) < 1e-5 and case["n"] == 200000,
                    "phase",
                )
                cases.append(case)
    write(
        "rail_middle",
        {
            "graph": graph,
            "cases": cases,
            "scope": "As in rail_spatial, with r adjusted once using phase slope n/r from the half-phase launch. Both uniform and shared spatial noise. No second flight.",
        },
    )


if __name__ == "__main__":
    main()
