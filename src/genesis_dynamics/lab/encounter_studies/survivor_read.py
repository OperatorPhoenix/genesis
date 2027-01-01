"""Matched fresh readers on actual and sham survivors. Diagnostic launches only."""

import numpy as np

from .clock_archive import ARCH, main, require, write
from .gap_probe import inject
from .gap_reader import packet
from .gap_recoil import materialize, step, wave
from .pair_removal import views


def trace(state, side, direction):
    n = 1344
    j = np.arange(n) - n // 2
    at = state.shape[1] // 2 + side
    crop = state[:, at - n // 2 : at + n // 2]
    v = materialize(views(crop))
    pulse = np.zeros((2, n))
    pulse[:, n // 2 - 480 : n // 2 + 480] = packet(-58, 18)
    if direction == "R":
        x, y = pulse[:, (-j + n // 2) % n]
        pulse = np.stack([-y, x])
    inject(v, pulse, 0.0005)
    r, s, h, a, _ = views(crop)
    b = wave(v[:, 8:16])
    q = r, s, h, a, b
    for t in range(1, 362):
        q = step(q)
        require(max(abs(q[3]).max(), abs(q[4]).max()) < 1.19, "active")
        if t == 1:
            require(abs(q[3] - 0.0005 * pulse).max() < 1e-13, "A1")
    # Reader support through 180 walks lies strictly inside this causal interior.
    return q[3][:, abs(j) <= 260]


def run(march, fn):
    logs = []
    for side in (0, 24):
        for t in (0, 1792, 4096):
            for reset in (0, 1):
                states = []
                for parent in ("solo", "pair"):
                    with np.load(
                        ARCH / f"{parent}_{t}_{side}_10_{reset}.npz", allow_pickle=False
                    ) as data:
                        states.append(data["initial"])
                for delay in (0, 2048, 6144):
                    if delay:
                        for z in states:
                            march(z, 2048 if delay == 2048 else 4096)
                    for direction in ("L", "R"):
                        u, v = (trace(z, side, direction) for z in states)
                        norm = np.sum(u * u)
                        require(abs(np.sum(v * v) / norm - 1) < 1e-9, "budget")
                        logs.append(
                            {
                                "side": side,
                                "t": t,
                                "reset": reset,
                                "delay": delay,
                                "direction": direction,
                                "wave": float(np.linalg.norm(u - v) / np.sqrt(norm)),
                                "tv": float(
                                    abs((u * u - v * v).sum(0)).sum() / (2 * norm)
                                ),
                            }
                        )
                print(logs[-1], flush=True)
                write("survivor_read", {"rows": logs})


if __name__ == "__main__":
    main(run)
