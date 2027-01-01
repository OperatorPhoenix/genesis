"""Separate opposed tracks after a field encounter. Keep shape and drift distinct."""

import json

import numpy as np

from .encounters import guard, place, save, trace
from .evidence import load, read
from .exterior import medium
from .inventory import OUT
from .runtime import digest, require
from .worlds import audit


def centers(z):
    w = abs(z[..., :2]).sum(axis=(1, 3))
    return (w @ np.arange(w.shape[1])) / w.sum(1)


def compare(controls, joint):
    r = joint - controls
    err = np.max(abs(r[..., :2]), axis=(1, 2, 3))
    return {
        "error": err.tolist(),
        "field": abs(r[..., 4]).max((1, 2)).tolist(),
        "centroid": (centers(joint) - centers(controls)).tolist(),
        "exact_sites": bool(
            np.array_equal(
                (joint[..., :2] != 0).any(-1), (controls[..., :2] != 0).any(-1)
            )
        ),
        "bright_sites": bool(
            np.array_equal(
                (abs(joint[..., :2]) > 1e-3).any(-1),
                (abs(controls[..., :2]) > 1e-3).any(-1),
            )
        ),
    }


def run(n=56, ticks=60):
    params = load("modes/rows.json")[0]["params"]
    csr, st = audit(medium(n, **params))
    folder = OUT / "passes"
    folder.mkdir(exist_ok=True)
    rows = []
    for d, q, k in [(3, 1, 0), (3, -1, 1), (4, 1, 0), (5, -1, 2)]:
        a = np.pad(place(n, True, (-2, -9, 1), 1, 0), ((0, 0), (0, 0), (0, 1)))
        b = np.pad(place(n, True, (-2 + d, 9, 3), q, k), ((0, 0), (0, 0), (0, 1)))
        h = [trace(st, z, ticks) for z in (a, b, np.zeros_like(a), a + b)]
        require(all(guard(z) for z in h), "guard")
        r = {
            "id": f"pass_{d}_{q}_{k}",
            "params": params,
            "n": n,
            "ticks": ticks,
            "delta": d,
            "q": q,
            "k": k,
            "csr": csr.csr_sha256,
            "hashes": list(map(digest, h)),
        }
        split = n // 2
        for key, s in [("a", slice(None, split)), ("b", slice(split, None))]:
            r[key] = compare((h[0] + h[1] - h[2])[:, s], h[3][:, s])
        r["final_residual"] = float(
            abs(h[3][-1] - (h[0][-1] + h[1][-1] - h[2][-1])).max()
        )
        save(folder, r, h)
        read("passes", r)
        print(
            r["id"],
            max(r["a"]["error"]),
            r["final_residual"],
            r["a"]["bright_sites"],
            flush=True,
        )
        rows.append(r)
        (folder / "rows.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    run()
