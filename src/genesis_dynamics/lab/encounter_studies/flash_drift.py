"""Signed post-flash ballistic coefficient. Free band projection vs native readback."""

import numpy as np

from .flash import T, encode, pack, r, radius, require, s, u, v, wave, write
from .gap_mode import rule
from .gap_tracks import mirror
from .product import transport


def velocity(z):
    n = z.shape[1]
    k = 2 * np.pi * np.fft.fftfreq(n)
    W = (
        np.array([[0.6, -0.8], [0.8, 0.6]])[None, :, :]
        * np.stack([np.exp(-1j * k), np.exp(1j * k)], axis=1)[:, None, :]
    )
    val, vec = np.linalg.eig(W)
    x = np.fft.fft(z).T
    projection = (vec.conj() * x[:, :, None]).sum(1)
    speed = -0.6 * np.sin(k[:, None]) / val.imag
    band = float((speed * abs(projection) ** 2).sum() / np.sum(abs(projection) ** 2))
    grad = 0.3 * (np.roll(z, -1, axis=1) - np.roll(z, 1, axis=1))
    time = transport(z) - 0.3 * (np.roll(z, -1, axis=1) + np.roll(z, 1, axis=1))
    kernel = grad.copy()
    for d in range(1, 21):
        kernel += (
            np.roll(grad, 2 * d, axis=1) + np.roll(grad, -2 * d, axis=1)
        ) / 9.0**d
    current = float(-np.sum(time * kernel) / (0.8 * np.sum(z * z)))
    require(abs(current - band) < 1e-13, "kernel vs bands")
    return band


def start(n):
    one = np.ones(n)
    x, y = np.zeros((2, n))
    x[n // 2 - 1] = 0.9
    x[n // 2], y[n // 2] = 1.02 * np.array([3, -1]) / np.sqrt(10.0)
    return pack(
        encode(u * one, r * one, r * radius * x, r * radius * y),
        encode(v * one, s * one, one * 0, one * 0),
        one * 0,
    )


def trial(st, z):
    n = len(z)
    mid = n // 2
    pos = np.arange(n) - mid
    events = []
    logs = []
    guard = 1.0
    for t in range(513):
        if z[:, 22].any():
            events.append([t, int(np.count_nonzero(z[:, 22])), float(z[mid, 22])])
        guard = min(guard, float(z[:, :22].min()))
        if t % 2 == 0:
            a = wave(z[:, :8]) / radius
            norm = (a * a).sum(axis=0)
            require(norm[[0, -1]].max() < 1e-18, "edge")
            if t in (0, 2, 4, 8, 16, 32, 64, 128, 256, 384, 512):
                logs.append(
                    [t, velocity(a), float(norm @ pos / norm.sum()), float(norm.sum())]
                )
        if t < 512:
            z = st.step(z.ravel()).reshape(z.shape)
    print(events[:4], len(events), guard, logs[:2], logs[-1], flush=True)
    return {"events": events, "guard": guard, "logs": logs}


def run():
    n = 1024
    z = start(n)
    rows = {}
    for mode in ("base", "turn"):
        csr, st = rule(n, mode)
        rows[mode] = {
            "csr": csr.csr_sha256,
            "direct": trial(st, z.copy()),
            "reverse": trial(st, mirror(z)),
        }
    h = float(T) * (0.02 * 2 + 0.02**2)
    theta = -2 * np.arctan(h)
    predicted = (
        0.81
        / (0.81 + 1.02**2)
        * (0.2 * (np.cos(2 * theta) - 1) - 4 / 15 * np.sin(2 * theta))
    )
    for side in ("direct", "reverse"):
        diff = np.array(rows["base"][side]["logs"]) - np.array(
            rows["turn"][side]["logs"]
        )
        print(side, predicted, diff[1:, 1], diff[-1, 2] / 255, flush=True)
    write("flash_drift", {"predicted": float(predicted), "rows": rows})


if __name__ == "__main__":
    run()
