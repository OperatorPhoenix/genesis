"""Sample sign-corrected source coordinates from matched slow incidences."""

import numpy as np

from .gap_recoil import END, N, initial, source, step
from .plane import OUT


def histories():
    clip = slice(N // 2 - 128, N // 2 + 128)
    paths = []
    for eps in (0.0, 0.001, 0.0005):
        q = initial(eps, False)
        old = source()[7, :, 0]
        old = np.pad(old, 64, mode="edge")
        trace = []
        for t in range(END + 1):
            r, _s, h, a, _b = q
            if t % 8 == 0:
                trace.append(
                    np.stack([*((-1) ** (t // 8) * a[:, clip]), r[clip], h[clip], old])
                )
            old = r[clip]
            q = step(q)
        paths.append(trace)
        print("replayed", eps, flush=True)
    np.save(OUT / "recoil_samples.npy", np.array(paths), allow_pickle=False)


if __name__ == "__main__":
    histories()
