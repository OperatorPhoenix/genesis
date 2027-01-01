"""Resolve individual signed turns at fixed sites of selected cold launches."""

import json

import numpy as np

from .cold_native import OUT, encode, fixed, pack, prepare, require, rule, wave, write


def run():
    n = 768
    seeds = json.loads((OUT / "cold_screen.json").read_text())["rows"]
    u, r, v, s = fixed(0)
    ones = np.ones(n)
    _, st = rule(n, "base")
    rows = []
    for i in (83, 51, 82, 114):
        a, b = prepare(seeds[i], n)
        state = pack(
            encode(u * ones, r * ones, r * a.real, r * a.imag),
            encode(v * ones, s * ones, s * b.real, s * b.imag),
            0 * ones,
        )
        series = []
        for t in range(353):
            require(state[:, :22].min() > 0, "guard")
            if t >= 192 and t % 2 == 0:
                x, y = wave(state[:, :8])
                series.append(x + 1j * y)
            if t < 352:
                state = st.step(state.ravel()).reshape(state.shape)
        z = np.array(series)
        k = int(np.argmax(np.min(abs(z), 0)))
        angle = np.angle(np.conj(z[:-1, k]) * z[1:, k])
        log = {
            "id": i,
            "site": k - n // 2,
            "minimum": float(abs(z[:, k]).min()),
            "turns": float(angle.sum() / (2 * np.pi)),
            "range": [float(angle.min()), float(angle.max())],
            "reversal": int(min((angle > 0).sum(), (angle < 0).sum())),
            "error8": float(abs(z[4:] + z[:-4]).max()),
        }
        print(log, flush=True)
        rows.append(log)
    write("cold_spin", {"rows": rows})


if __name__ == "__main__":
    run()
