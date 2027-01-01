"""Prepared and unprepared periodic starts. No interventions from observations."""

import json

import numpy as np

from .architecture import clock_seed
from .clock_trials import locate
from .encounters import board, trace
from .inventory import OUT
from .runtime import digest, winding


def detect(frames):
    """Single clean primary square with signed quarter-turn steps, either relay parity."""
    seen = [locate(x) for x in frames]
    if any(x is None for x in seen):
        return None
    q = [winding(x[1]) for x in seen]
    if q[0] is None or abs(q[0]) != 1 or len(set(q)) != 1:
        return None
    stride = frames.shape[-1] // 2
    n = len(frames[0])
    shifts = set()
    turns = set()
    for (p, v), (r, w) in zip(seen, seen[stride:]):
        shifts.add(tuple(map(int, (np.array(r) - p + n // 2) % n - n // 2)))
        quarter = v[:, [1, 0]] * [-1, 1]
        turn = 1 if (quarter * w).sum() > 0 else -1
        if abs(w - turn * quarter).max() > 1e-8:
            return None
        turns.add(turn)
    if len(shifts) != 1 or len(turns) != 1:
        return None
    return {
        "q": q[0],
        "shift": list(shifts.pop()),
        "turn": turns.pop(),
        "stride": stride,
    }


def trial(buf, kind, seed, n=12):
    csr, st = board(buf, n)
    rng = np.random.default_rng(seed)
    start = clock_seed(1, 1, buf, n)
    z = start.copy()
    forced = 0
    if kind == "hot":
        z = rng.uniform(-1, 1, z.shape)
    elif kind == "patch":
        z.fill(0)
        z[5:7, 5:7] = rng.uniform(-1, 1, z[5:7, 5:7].shape)
    elif kind == "damage":
        ix = np.argwhere(z != 0)
        z[tuple(ix[rng.integers(len(ix))])] = 0
    elif kind == "site":
        ix = np.argwhere(z.any(-1))
        z[tuple(ix[rng.integers(len(ix))])] = 0
    elif kind.startswith("noise"):
        forced = float(kind[5:])
    else:
        raise ValueError(kind)
    frames = [z]
    for t in range(64):
        z = st.step(z.ravel()).reshape(z.shape)
        if forced:
            z = np.clip(z + rng.uniform(-forced, forced, z.shape), -1, 1)
        frames.append(z)
    tail = trace(st, z, 32)
    data = np.concatenate((frames[:-1], tail))
    # 96 is a common period for the clean reference on a 12x12 torus.
    result = {
        "buffered": buf,
        "kind": kind,
        "seed": seed,
        "n": n,
        "csr": csr.csr_sha256,
        "trace": digest(data),
        "detected": detect(data[-17:]),
        "active": int(z.any(-1).sum()),
        "sites": int(data[-1].any(-1).sum()),
        "error": float(abs(data[-1] - start).max()),
        "during_max_error": None,
    }
    if forced:
        ref = trace(st, start, 64)
        result["during_max_error"] = float(abs(data[:65] - ref).max())
    return result, data


def run():
    out = OUT / "stress"
    out.mkdir(exist_ok=True, parents=True)
    rows = []
    for split, base in [("explore", 31000), ("holdout", 91000)]:
        for buf in (False, True):
            for kind in [
                "patch",
                "hot",
                "damage",
                "site",
                "noise1e-7",
                "noise1e-5",
                "noise0.01",
            ]:
                for seed in range(base, base + 16):
                    r, _ = trial(buf, kind, seed)
                    rows.append(dict(split=split, **r))
                print(split, buf, kind, flush=True)
                (out / "runs.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    run()
