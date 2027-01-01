"""Full finite cycle Gram inversion at all ten arrival phases."""

import json
from hashlib import sha256

import numpy as np

from .audit import OUT, require, write
from .contender_raw import circuit, loops, prepare, projected
from .triggerport import contrast

PIN = "fa960eb411c6d5e550996c374352d3add786f60c226afc4b4e946482c7e98d73"


def solve(g, r):
    raw, stages = prepare(g, r["seed"])
    mask = np.array(r["mask"])
    require(np.array_equal(mask, np.argmax((raw[..., g.x] ** 2).sum(-1), -1)), "seed")
    vec = projected(mask, loops(mask))
    costs = np.array([c["unit_cost"] for c in r["cycles"]])
    for v, old in zip(vec, r["cycles"], strict=True):
        require(
            np.array_equal(v["sites"], old["sites"])
            and abs(v["unit_cost"] - old["unit_cost"]) < 1e-12
            and v["residual"] < 1e-12,
            "cycle",
        )
    rows = np.stack([v["vector"].flatten() for v in vec]) * np.sqrt(costs[:, None])
    gram = rows @ rows.T
    overlaps = np.array([h["projection"] for h in r["history"][-20:]]) * np.sqrt(costs)
    j = np.linalg.solve(gram, overlaps.T).T
    flips = [
        {
            "t": 111 + i,
            "cycle": c,
            "raw": r["history"][111 + i]["projection"][c],
            "j": j[10 + i, c],
        }
        for i, c in np.argwhere(j[-10:] * overlaps[-10:] < 0)
    ]
    phase = []
    for t in range(111, 121):
        s = (-t) % 10
        bank = g.banks[s]
        require(
            np.array_equal(stages[s][:29], np.arange(bank, bank + 58, 2)),
            "paired offsets",
        )
        x = contrast(raw, bank, 29)
        phase.append(
            {
                "t": t,
                "stage": s,
                "first": t % 10,
                "bank": bank,
                "initial_norm": np.linalg.norm(x),
                "initial_max": np.max(abs(x)),
            }
        )
    report = {
        "seed": r["seed"],
        "phase": phase,
        "gram": gram.tolist(),
        "currents101_120": j.tolist(),
        "condition": np.linalg.cond(gram),
        "minimum": abs(j[-10:]).min(),
        "max_change": abs(j[-10:] - j[:10]).max(),
        "residual": abs(j @ gram - overlaps).max(),
        "flips": flips,
    }
    print(r["seed"], report["minimum"], report["max_change"], flips)
    return report


def main():
    source = (OUT / "contender_raw.json").read_bytes()
    require(sha256(source).hexdigest() == PIN, "source")
    g = circuit()
    write(
        "contender_gram",
        {
            "pin": PIN,
            "runs": [solve(g, r) for r in json.loads(source)["runs"]],
            "scope": "Projection coefficients in the frozen periodic fixed space. Stored raw signs refer to normalized nonorthogonal projections. No instantaneous current or infinite limit inferred.",
        },
    )


if __name__ == "__main__":
    main()
