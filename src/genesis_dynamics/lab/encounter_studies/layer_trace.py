"""Finite continuation of the frozen six-layer circuit."""

import json
from itertools import product

import numpy as np

from .fabric_freeze import pinned
from .layer_ports import OUT, D, build, compile_rows, require


def run():
    src, rows, bounds = build()
    csr, step = compile_rows(rows)
    prior = pinned(
        OUT / "layer_ports.json",
        "57b14a6aa6cc1a71f1882d0fe540559dad5d637c0af4fc67d7f2b1ae3ce413ec",
    )
    require(prior["csr"] == csr.csr_sha256, "same circuit")
    cases = []
    for k, s in product(range(4), (-1, 1)):
        x = np.ones(len(rows))
        x[: len(src)] = [
            v[k % 2] if i % 2 else s * v[k // 2] for i, v in enumerate(src)
        ]
        x[-1] = s
        history = []
        for t in range(1, 41):
            old = x.copy()
            x = step.step(x)
            low = float(abs(x).min())
            require(low > 0.743, "sample margin")
            if t < 6:
                require((x[bounds[t - 1][1] : -1] > 0).all(), "future layers")
            if t == 6:
                require(
                    x[-2:].tolist() == prior["cases"][len(cases)]["ports"],
                    "same sample",
                )
            history.append([*x[-2:].tolist(), low, float(abs(x - old).max())])
        cases.append(history)
    a = np.array(cases).reshape(4, 2, 40, 4)
    scores = np.array(D) @ np.sign(a[:, :, :, 0] * a[:, :, :, 1]).mean(1)
    spread = np.ptp(np.sort(a[:, :, :, :2], axis=1), axis=0)
    require((scores[5:] == 4).all() and spread[:, 5:].max() < 1e-13, "ports")
    doc = {
        "csr": csr.csr_sha256,
        "columns": ["c", "d", "min absolute state", "sup step"],
        "same_order_as": "layer_ports",
        "cases": cases,
        "scores": scores.tolist(),
        "spread": spread.tolist(),
    }
    (OUT / "layer_trace.json").write_text(json.dumps(doc, indent=2))
    print(
        a[:, :, :, 2].min(),
        a[:, :, -1, 3].max(),
        spread[:, 5:].max(),
        scores,
        a[0, 1, -1],
    )


if __name__ == "__main__":
    run()
