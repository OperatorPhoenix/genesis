"""Relaunch from generation 70 on uniform magnitude. Physical versus sign comparisons."""

import json
from fractions import Fraction as F
from itertools import product

import numpy as np

from .fabric_native import A, advance, frame, vacuum
from .guide import OUT, bits, build, coords, require, write


def bracket():
    c, tau = F(16, 11), F(1, 2**20)

    def delta(x):
        y = 8 * x / (c + 8 * x) - tau
        return 16 * y**3 / (c + 32 * y**3) - tau - x

    lo, hi = F("0.4434929834323935"), F("0.4434929834323938")
    require(delta(lo) > 0 > delta(hi), "shell fixed amplitude")
    return [str(lo), str(hi)]


def run():
    data = json.loads((OUT / "fabric_charge.json").read_text())
    a, b = [
        bits(w[70]) for w in json.loads((OUT / "plane.json").read_text())["worlds"][:2]
    ]
    tip = bits(product((-12, -10), (7, 9)))
    n = 112
    x, y = np.arange(-88, 24), np.arange(-24, 88)
    vac = vacuum(x, y)
    csr, st = build(n)

    def launch(code):
        z = A * vac
        for i, j in coords(code):
            if i in x and j in y:
                z[j - y[0], i - x[0]] *= -1
        return frame(z)

    worlds = [launch(q) for q in (a, b, a ^ tip, b ^ tip)]
    merged = []
    for point, t in data["merges"]:
        require(t == 1, "one tick")
        w = launch(b ^ bits([point]))
        merged.append(float(abs(advance(st, w) - advance(st, worlds[1])).max()))
    require(max(merged) < 1e-14, "native merges")
    logs = []
    for t in range(21):
        obs = [v[40:-40, 40:-40, 0] for v in worlds]
        i, j = np.where(np.prod(np.sign(obs), axis=0) < 0)
        mixed = obs[0] + obs[1] - obs[2] - obs[3]
        logs.append(
            {
                "xor": sorted(zip(x[j + 40].tolist(), y[i + 40].tolist())),
                "physical": float(abs(mixed).max()),
            }
        )
        if t < 20:
            worlds = [advance(st, v) for v in worlds]
    require(
        not any(row["xor"] for row in logs[:20])
        and logs[20]["xor"] == [(-34, 32), (-34, 34)],
        "joint",
    )
    print(
        merged,
        next((i for i, q in enumerate(logs) if q["physical"] > 1e-12), None),
        logs[-1],
    )
    write(
        "fabric_joint",
        {"csr": csr.csr_sha256, "bracket": bracket(), "merged": merged, "patch": logs},
    )


if __name__ == "__main__":
    run()
