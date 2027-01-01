"""Alternating response, single-site control and matched return knockouts."""

import numpy as np

from .capacity import OUT, require, write
from .medium import build, decode, encode, start
from .medium_trials import step


def project(z):
    u, p, q, x, y, h = decode(z)
    return np.array([u, np.hypot(p, q), np.hypot(x, y), h])


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    spectra = []
    single = []
    controls = []
    for m in (-1, 0, 1):
        _, st = build(4, m)
        for h in (0.01, 0.04, 0.2, 0.3):
            for direction in (1, -1):
                pattern = np.array([1, direction] * 2)

                def read(s, st=st, pattern=pattern):
                    return project(step(st, encode(s))) @ pattern / 4

                s = start(4, m, h)
                matrices = []
                for eps in (1e-5, 1e-7):
                    cols = []
                    for j in (0, 1, 3, 5):
                        d = np.zeros_like(s)
                        d[j] = eps * pattern
                        cols.append((read(s + d) - read(s - d)) / (2 * eps))
                    matrices.append(np.array(cols).T)
                M = matrices[-1]
                require(abs(M - matrices[0]).max() < 1e-6, "derivative")
                roots = np.linalg.eigvals(M)
                spectra.append([m, h, direction, float(max(abs(roots))), M.tolist()])
                print(m, h, direction, max(abs(roots)), flush=True)
        for n in (7, 8, 31, 32):
            _, st = build(n, m)
            s = start(n, m, 0.04)
            s[1, 0] += 1e-7
            z = encode(s)
            data = []
            fail = None
            for t in range(1, 1801):
                z = step(st, z)
                if z[:, :20].min() <= 0:
                    fail = t
                    break
                if t in (64, 256, 512, 1024, 1800):
                    w = project(z)[1]
                    fft = abs(np.fft.rfft(w - w.mean())) / n
                    data.append(
                        [t, int(fft.argmax()), float(fft.max()), float(np.ptp(w))]
                    )
            single.append({"m": m, "n": n, "fail": fail, "data": data})
            print("site", m, n, fail, data[-1], flush=True)
        for emit, back in ((True, True), (False, True), (True, False)):
            _, st = build(32, m, emit, back)
            s = start(32, m, 0.04)
            a = encode(s)
            s[3, 0] += 0.005
            b = encode(s)
            obs = []
            for t in range(1, 17):
                x, y = step(st, a), step(st, b)

                def turn(z, w):
                    _, p, q, *_ = decode(z)
                    _, r, v, *_ = decode(w)
                    return (p * v - q * r) / (np.hypot(p, q) * np.hypot(r, v))

                obs.append(
                    [
                        t,
                        float(abs(b[:, 20] - a[:, 20]).max()),
                        float(abs(turn(a, x) - turn(b, y)).max()),
                        float(abs(turn(a, x) - turn(b, y))[3]),
                    ]
                )
                a, b = x, y
            controls.append({"m": m, "emit": emit, "back": back, "values": obs})
            print("control", m, emit, back, np.max(obs, 0), flush=True)
    write(
        "medium_response", {"spectra": spectra, "single": single, "controls": controls}
    )


if __name__ == "__main__":
    run()
