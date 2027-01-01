"""From zero asymptotic free drift. Both timing classes, reflection and no turn."""

import numpy as np

from .carry_blind import native
from .flash_drift import (
    T,
    encode,
    mirror,
    pack,
    r,
    radius,
    require,
    rule,
    s,
    u,
    v,
    velocity,
    wave,
    write,
)


def start(n):
    one = np.ones(n)
    x, y = np.zeros((2, n))
    x[n // 2 - 1], y[n // 2 + 1] = 0.9 * np.array([3, 1]) / np.sqrt(10.0)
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
    centroids = []
    for t in range(1025):
        if z[:, 22].any():
            events.append([t, int(np.count_nonzero(z[:, 22])), float(z[mid, 22])])
        guard = min(guard, float(z[:, :22].min()))
        if t % 2 == 0:
            a = wave(z[:, :8]) / radius
            norm = (a * a).sum(axis=0)
            require(norm[[0, -1]].max() < 1e-18, "halo")
            centroids.append(float(norm @ pos / norm.sum()))
            if t in (0, 2, 4, 8, 16, 32, 64, 128, 256, 384, 512, 768, 1024):
                before = a
                speeds = [velocity(a * (pos % 2 == k)) for k in (0, 1)]
                logs.append([t, velocity(a), *speeds, centroids[-1], float(norm.sum())])
        else:
            b = wave(z[:, 8:16]) / radius
            if logs[-1][0] == t - 1:
                d, _ = native(before, b)
                logs[-1].extend(d.sum(axis=1)[1:].tolist())
                for k in (0, 1):
                    e, _ = native(before * (pos % 2 == k), b * (pos % 2 != k))
                    logs[-1].append(float(e[2].sum()))
        if t < 1024:
            z = st.step(z.ravel()).reshape(z.shape)
    print(events[:4], len(events), guard, logs[:2], logs[-1], flush=True)
    return {"events": events, "guard": guard, "logs": logs, "centroids": centroids}


def run():
    n = 1152
    z = start(n)
    rows = {}
    for mode in ("base", "turn"):
        csr, st = rule(n, mode)
        rows[mode] = {
            "csr": csr.csr_sha256,
            "direct": trial(st, z.copy()),
            "reverse": trial(st, mirror(z)),
        }
    predicted = -np.sin(-4 * np.arctan(float(T) * 0.0404)) / 3 * 0.81 / (1.02**2 + 0.81)
    write("flash_null", {"predicted": float(predicted), "rows": rows})


if __name__ == "__main__":
    run()
