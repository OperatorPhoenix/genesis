"""Conjugate half-period preparations on the native five-stage reciprocal cell."""

from hashlib import sha256
from types import FunctionType

import numpy as np

from .audit import OUT
from .carrier_renewal import setup
from .wavework import R, U, contrast, energy, put, require, section, write

SHAPE = (16, 4, 4)
END = 32
SNAP = (0, 1, 2, 3, 4, 8, 16, 32)


def trial(g, step, a, h, b):
    stages = FunctionType(section.__code__, dict(section.__globals__, SH=SHAPE))
    state = np.zeros((*SHAPE, 6))
    x, y, z = np.indices(SHAPE)
    sign = (-1.0) ** y
    state[..., 0] = (
        sign
        * (z == 0)
        * (
            a * ((x == 15).astype(float) - (x == 7))
            + b * ((x == 2).astype(float) + (x == 10))
        )
    )
    state[..., 4] = sign * (z == 0) * h * ((x == 15).astype(float) - (x == 7))
    zero = np.full((*SHAPE, g.n), U)
    zero[..., :8] += R * np.array([1, -1] * 4)
    raw = zero.copy()
    put(raw, g.banks[0], state)
    snapshots = []
    frames = []
    peak = sym = 0.0
    low = raw.min()
    for n in range(END + 1):
        cur = contrast(raw, g.banks[0], 6)
        if n in SNAP:
            snapshots.append(raw.copy())
        parity = (-1.0) ** (n + x + z)
        want = cur.copy()
        want[..., [0, 4]] *= parity[..., None]
        want[..., [1, 3]] *= -parity[..., None]
        want[..., [2, 5]] *= -1
        sym = max(sym, np.max(abs(want - np.roll(cur, 8, 0))))
        totals = energy(cur)

        def read(i, cur=cur):
            v = cur[i, 0, 0]
            return [*v, v[3] * v[1] - v[4] * v[0]]

        frames.append({"n": n, "R": read(0), "D": read(1), "stock": totals})
        if n == END:
            break
        for k, stage in enumerate(stages(state)):
            target = zero.copy()
            put(target, g.banks[(k + 1) % 5], stage)
            raw = step.step(raw.ravel()).reshape(raw.shape)
            low = min(low, raw.min())
            peak = max(peak, np.max(abs(raw - target)))
        state = stage
    H = 8 * (a * a + h * h + b * b)
    Q = -8 * a * h
    f2 = a * b / (512 * (1 - a * a / 64))
    q2 = -a * h / 64
    residual = max(
        abs(frames[2]["R"][2] - f2),
        abs(frames[2]["R"][6] - q2),
        max(
            max(abs(t["stock"]["charge"] - Q), abs(t["stock"]["total"] - H))
            for t in frames
        ),
    )
    print(a, h, b, frames[2]["R"], peak, sym, residual)
    require(low > 0 and max(residual, sym, peak) < 1e-11, "native recurrence and signs")
    return {
        "a": a,
        "h": h,
        "b": b,
        "H": H,
        "Q": Q,
        "f2": f2,
        "q2": q2,
        "residual": residual,
        "peak": peak,
        "low": low,
        "sym": sym,
        "frames": frames,
    }, np.stack(snapshots)


def main():
    build = FunctionType(setup.__code__, dict(setup.__globals__, shape=SHAPE))
    g, step, graph = build()
    rows = {}
    snaps = {}
    b = 0.007
    params = {
        "blank": (0.0, 0.0, 0.0),
        "first": (0.006, 0.008, 0.0),
        "second": (0.0, 0.0, b),
        "reversed_b": (0.006, 0.008, -b),
    }
    for k, (a, h) in enumerate(
        [(0.006, 0.008), (0.05 / 13, 0.12 / 13), (0.07 / 25, 0.24 / 25)]
    ):
        for sign in [1, -1]:
            params[f"pair{k}_{sign}"] = (a, h * sign, b)
    for name, values in params.items():
        rows[name], snaps[name] = trial(g, step, *values)
    errors = []
    for k in range(3):
        plus, minus = [snaps[f"pair{k}_{s}"] for s in [1, -1]]
        p, m = [contrast(raw, g.banks[0], 6) for raw in (plus, minus)]
        errors.append(np.max(abs(p * [1, -1, 1, 1, -1, 1] - m)))
    require(max(errors) < 1e-11, "conjugate sign")
    path = OUT / "carrier_conjugate.npz"
    np.savez_compressed(path, **snaps)
    write(
        "carrier_conjugate",
        {
            "shape": SHAPE,
            "graph": graph,
            "sections": SNAP,
            "raw_sha256": sha256(path.read_bytes()).hexdigest(),
            "hand_errors": errors,
            "read": "x y F x_lag y_lag G local_Q at y=z=0",
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
