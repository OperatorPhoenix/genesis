"""Local rolling detector for disordered boards, including other distant debris."""

import json

import numpy as np

from .architecture import clock_seed
from .encounters import board, trace
from .evidence import load
from .inventory import OUT
from .runtime import require, winding
from .stress import trial


def patches(z, cut):
    active = (abs(z[..., :2]) > cut).any(-1)
    full = active & np.roll(active, -1, 0)
    full &= np.roll(full, -1, 1)
    if not full.any():
        return {}
    out = {}
    for y, x in zip(*np.where(full)):
        ix = (y + np.arange(-1, 3)) % len(z)
        jx = (x + np.arange(-1, 3)) % len(z)
        if active[np.ix_(ix, jx)].sum() != 4:
            continue
        v = z[np.ix_(ix, jx)][[1, 1, 2, 2], [1, 2, 2, 1], :2]
        if winding(v) in (1, -1):
            out[int(y), int(x)] = v
    return out


def find(data, cut):
    n = len(data[0])
    step = data.shape[-1] // 2
    hits = []
    frames = [patches(z, cut) for z in data]
    for i, frame in enumerate(frames[:-16]):
        for p, v in frame.items():
            for dy, dx in [(0, 0), (1, 0), (-1, 0), (0, -1), (0, 1)]:
                for parity in range(step):
                    for turn in (-1, 1):
                        expected = v
                        for j in range(1, 17):
                            t = (j + parity) // step
                            if (j + parity) % step == 0:
                                expected = expected[:, [1, 0]] * [-turn, turn]
                            w = frames[i + j].get(
                                ((p[0] + dy * t) % n, (p[1] + dx * t) % n)
                            )
                            if w is None or abs(expected - w).max() > 1e-8:
                                break
                        else:
                            hits.append([i, p, dy, dx, parity, turn])
    return hits


def run():
    for b in (False, True):
        _, st = board(b, 12)
        z = clock_seed(1, 1, b)
        h = trace(st, z, 16)
        h[:, 0, 0, 0] = 0.2
        require(bool(find(h, 0)), "planted local clock missed")
    out = []
    for r in load("stress/runs.json"):
        if r["kind"] not in ("hot", "patch", "noise0.01"):
            continue
        result, data = trial(r["buffered"], r["kind"], r["seed"])
        require(result["trace"] == r["trace"], "stress mismatch")
        item = {k: r[k] for k in ("split", "kind", "seed", "buffered")}
        if r["kind"] == "noise0.01":
            _, st = board(r["buffered"], 12)
            follow = trace(st, data[-1], 32)
            item["follow"] = find(follow, 0)
        else:
            item["raw"] = find(data, 0)
            item["bright"] = find(data, 1e-3)
        out.append(item)
    (OUT / "nucleation.json").write_text(json.dumps(out))


if __name__ == "__main__":
    run()
