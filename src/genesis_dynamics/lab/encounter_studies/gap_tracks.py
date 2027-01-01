"""Follow rather than discard the outward peaks. Same fixed native wiring."""

import numpy as np

from .gap_release import require, rule, start, wave, write


def mirror(v):
    q = v[-np.arange(len(v))].copy()
    for k in (4, 12, 18):
        q[:, k : k + 4] = q[:, [k + 3, k + 2, k, k + 1]]
    return q


def run():
    n = 1024
    mid = n // 2
    j = np.arange(n) - mid
    csr, st = rule(n, "base")
    v = start(n)
    flip = np.isin(j % 4, [1, 2])
    v[flip, 4:8] = v[flip][:, [5, 4, 7, 6]]
    pair = [v, mirror(v)]
    logs = []
    worst = 0.0
    for t in range(433):
        worst = max(worst, float(abs(mirror(pair[0]) - pair[1]).max()))
        require(min(z[:, :22].min() for z in pair) > 0, "rails")
        if t % 2 == 0:
            a = wave(pair[0][:, :8])
            power = (a * a).sum(0)
            power /= power.sum()
            windows = np.convolve(power, np.ones(17), "valid")
            row = []
            for side in (j[8:-8] < -8, j[8:-8] > 8):
                i = int(np.argmax(windows * side)) + 8
                row.append(
                    [
                        i - mid,
                        float(windows[i - 8]),
                        float(power[i - 8 : i + 9] @ j[i - 8 : i + 9] / windows[i - 8]),
                    ]
                )
            logs.append(
                [t, *row, float(power[j < -64].sum()), float(power[j > 64].sum())]
            )
            if t in (64, 128, 192, 240, 320, 400, 432):
                print(logs[-1], flush=True)
        if t < 432:
            pair = [st.step(z.ravel()).reshape(z.shape) for z in pair]
    print(worst)
    write("gap_tracks", {"csr": csr.csr_sha256, "mirror_error": worst, "rows": logs})


if __name__ == "__main__":
    run()
