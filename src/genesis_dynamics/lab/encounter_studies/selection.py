"""Prepared 3210 direction selection. Track continuous bond bottlenecks through the transient."""

import numpy as np

from ..runtime import require
from .slow import OUT, build, m, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 384
    _, st = build(n)

    def tick(z):
        return st.step(z.ravel()).reshape(n, 4)

    i = n // 2 - 1
    z = m.seed(24, n, i + 1 - 114)
    for _ in range(400):
        z = tick(z)
    phase = tick(np.roll(z, 34, axis=0))
    require(not phase[: i - 30].any() and not phase[i + 32 :].any(), "pad")
    logs = []
    for j, v in enumerate([[0.70, 0.44, 0.55, 0.04], [0.99, 0.02, 0.06, -0.06]]):
        for flip in [None, 1, 0, 2, 3]:
            z = phase.copy()
            z[i - 1] = 0
            z[i + 2] = v
            if flip is not None:
                z[i, flip] *= -1
            h = []
            death = None
            strength = np.zeros(n - 1)
            strength[i] = np.inf
            for t in range(151):
                power = (z * z).sum(1)
                if not power.any():
                    death = t
                    break
                require(not z[[0, -1]].any(), "seam")
                if t:
                    strength = np.maximum.reduce(
                        [strength, np.r_[strength[1:], 0], np.r_[0, strength[:-1]]]
                    )
                strength = np.minimum(strength, np.minimum(power[:-1], power[1:]))
                h.append(
                    [
                        (np.flatnonzero(power > 1) - i).tolist(),
                        power.max(),
                        strength.max(),
                    ]
                )
                if t < 150:
                    z = tick(z)
            target = np.roll(phase if j else phase[::-1], 30 if j else -29, axis=0)
            err = abs(z - target).max()
            anchor = i + (30 if j else -29)
            if flip == 0 and j == 1:
                anchor = i - 30
                err = abs(z - np.roll(phase[::-1], -30, axis=0)).max()
            if flip is None:
                require(
                    err < 1e-7 and h[-1][0] == [anchor - i, anchor - i + 1], "direction"
                )
            if flip == 1:
                require(death == 54 + j * 3, "extinction")
            print(
                j,
                flip,
                death,
                h[-1][0],
                err,
                strength[anchor],
                min(q[1] for q in h),
                [t for t, q in enumerate(h) if not q[0]][:10],
            )
            logs.append(
                {
                    "v": v,
                    "flip": flip,
                    "death": death,
                    "err": err,
                    "bottleneck": strength[anchor],
                    "history": h,
                }
            )
    write("selection", logs)


if __name__ == "__main__":
    main()
