"""Compact restartable windows for the d24 pair, removals and matched shams."""

import numpy as np

from .pair_removal import J, N, flat, main, mix, powers, require, template, write
from .plane import OUT

TIMES = np.concatenate(
    [
        np.arange(i, i + (48 if i < 8128 else 65))
        for i in (0, 128, 512, 1024, 2048, 4096, 6144, 8128)
    ]
)
ARCH = OUT / "pair_windows"


def capture(march, fn, z, side):
    q = z.copy()
    buf = np.empty_like(q)
    last = 0
    frames = []
    local = slice(N // 2 + side - 8, N // 2 + side + 9)
    for i in TIMES[::2]:
        i = int(i)
        march(q, i - last)
        frames.append(q[:, local].copy())
        if i == 8192:
            break
        require(fn(N, 2, q, buf) == 1, "active")
        frames.append(buf[:, local].copy())
        last = i + 2
    require(
        len(frames) == len(TIMES) and abs(powers(q) - powers(z)).max() < 1e-9, "frames"
    )
    return np.array(frames), q


def run(march, fn):
    ARCH.mkdir(exist_ok=True)
    base = flat(mix(N, 24, 2))
    quiet = flat(template(N, 0, 0))
    quiet[:] = quiet[:, 0, None].copy()
    quiet[3:] = 0
    meta = []
    solo = {side: flat(template(N, 2 if side else 0, side)) for side in (0, 24)}
    target = {side: powers(q) for side, q in solo.items()}
    prev = 0
    for t in (0, 1792, 4096):
        for q in (base, *solo.values()):
            march(q, t - prev)
        prev = t
        for side in (0, 24):
            for parent, z in (("pair", base), ("solo", solo[side])):
                for boundary, reset in (
                    (None, False),
                    (10, False),
                    (10, True),
                    (13, False),
                    (13, True),
                ):
                    x = z.copy()
                    if boundary is not None:
                        remove = J > boundary if side == 0 else J <= boundary
                        x[:, remove] = quiet[:, remove]
                    before = powers(x)
                    if reset:
                        for k, f in enumerate(np.sqrt(target[side] / before)):
                            x[3:5, k::2] *= f
                        require(
                            abs(powers(x) - target[side]).max() < 1e-12, "parity reset"
                        )
                    name = f"{parent}_{t}_{side}_{boundary}_{int(reset)}"
                    frames, end = capture(march, fn, x, side)
                    np.savez_compressed(
                        ARCH / (name + ".npz"), initial=x, t=TIMES, local=frames
                    )
                    meta.append(
                        {
                            "name": name,
                            "parent": parent,
                            "t": t,
                            "side": side,
                            "boundary": boundary,
                            "reset": reset,
                            "before": before.tolist(),
                            "after": powers(x).tolist(),
                            "outer": float((end[3:5, abs(J - side) > 16] ** 2).sum()),
                        }
                    )
                    print(name, flush=True)
                    write(
                        "pair_windows",
                        {
                            "fields": ["rA", "rB", "h", "xA", "yA", "xB", "yB"],
                            "rows": meta,
                        },
                    )


if __name__ == "__main__":
    main(run)
