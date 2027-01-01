"""Blind phase panel. Only baseline scalar readings are exported before freeze."""

import hashlib
import json
import secrets

import numpy as np

from .full_movie import OUT, movie, require, rule
from .timing import fixed

LOCK = OUT.parent / "engine" / "phase_order.json"


def seeds():
    for i, (t, side, key, start) in enumerate(
        [
            (6144, 0, "01", 134),
            (6144, 24, "01", 524),
            (1792, 0, "10", 1034),
            (1792, 24, "10", 2048),
            (6144, 0, "10", 4098),
            (6144, 24, "10", 6148),
            (1792, 0, "01", 8136),
            (1792, 24, "01", 22),
        ]
    ):
        name = f"graft_parts_{t}_{side}_{key}"
        with np.load(OUT / (name + ".npz"), allow_pickle=False) as f:
            k = int(np.flatnonzero(f["t"] == start)[0])
            local = f["local"][k : k + 5]
        yield f"{name}:{start}", local[0], local
    for scale in (1.0, 1e-7):
        z = np.zeros((7, 17))
        z[:2] = fixed(0)[[1, 3], None]
        z[3:5, 4:13:2] = 0.0001 * np.array([[1, -2, 3, 1, -1], [2, 1, -1, -2, 2]])
        z[3:5, 8] *= scale
        yield f"quiet:{scale}", z, None


def prepare():
    cases = list(seeds())
    if not LOCK.exists():
        ids = [secrets.token_hex(6) for _ in cases]
        with LOCK.open("x") as f:
            json.dump(ids, f)
    ids = json.loads(LOCK.read_text())
    require(len(set(ids)) == len(cases) == len(ids), "panel")
    _, st = rule(64, "base")
    for key, (name, z, local) in sorted(zip(ids, cases)):
        padded = np.pad(z, ((0, 0), (24, 23)), mode="edge")
        base = movie(padded, st, "base")
        if local is not None:
            require(
                abs(base[:5, [3, 4, 2, 5, 6, 7, 8], 28:37] - local[:, :, 4:13]).max()
                < 1e-12,
                "window replay",
            )
        else:
            require(not base[:5, 2].any(), "quiet control")
        yield key, name, padded, base, st


def inputs():
    rows = []
    for key, _, _, b, _ in prepare():
        rows.append(
            {
                "id": key,
                "n0": b[0, 0, 28:37:2].tolist(),
                "n2": b[2, 0, 29:36:2].tolist(),
                "n4": b[4, 0, 30:35:2].tolist(),
                "h": b[1, 2, 29:36:2].tolist(),
            }
        )
    raw = json.dumps({"rows": rows}, allow_nan=False).encode()
    path = OUT / "phase_inputs.json"
    if path.exists():
        require(path.read_bytes() == raw, "panel changed")
    else:
        path.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    inputs()
