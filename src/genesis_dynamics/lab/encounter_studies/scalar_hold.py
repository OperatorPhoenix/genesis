"""Separate scalar preparation from post-freeze response scoring."""

import numpy as np

from .pair_removal import J, N, flat, main, mix, powers, require, template, write


def cases(march):
    base = flat(mix(N, 24, 2))
    solo = {s: flat(template(N, 2 if s else 0, s)) for s in (0, 24)}
    targets = {s: powers(z) for s, z in solo.items()}
    quiet = solo[0][:, 0, None].copy()
    quiet[3:] = 0
    prev = 0
    for t in (2304, 3072, 3584, 5120, 6144):
        for z in (base, *solo.values()):
            march(z, t - prev)
        prev = t
        for side in (0, 24):
            for name, src in (("pair", base), ("solo", solo[side])):
                x = src.copy()
                x[:, J > 10 if side == 0 else J <= 10] = quiet
                for k, f in enumerate(np.sqrt(targets[side] / powers(x))):
                    x[3:5, k::2] *= f
                require(abs(powers(x) - targets[side]).max() < 1e-12, "budget")
                yield f"{name}_{t}_{side}", side, x


def prepare(march, fn):
    write(
        "scalar_hold",
        {
            label: float(np.sum(x[3:5, N // 2 + side] ** 2))
            for label, side, x in cases(march)
        },
    )


if __name__ == "__main__":
    main(prepare)
