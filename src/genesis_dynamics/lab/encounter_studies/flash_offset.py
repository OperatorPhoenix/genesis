"""Matched sign-class readout after one field event. No fitting of translation."""

import numpy as np

from .flash_drift import (
    T,
    mirror,
    r,
    radius,
    require,
    rule,
    s,
    transport,
    velocity,
    wave,
    write,
)
from .joint_turn import materialize
from .latent_turn import ordinary

N = 2112
J = np.arange(N) - N // 2
F = float(T) * (0.0404)
D = np.sqrt(5 * (1 + F * F))
P = 0.9 * radius


def launch(site, back):
    x, y = np.array([2 - F, 1 + 2 * F]) / D
    z = np.zeros((2, N))
    z[0, N // 2 - 1] = P * (0.6 * x + 0.8 * y)
    z[1, N // 2 + 1] = P * (-0.8 * x + 0.6 * y)
    z[:, N // 2 + site] = radius * 1.02 * np.array([3, -1]) / np.sqrt(10.0)
    one = np.ones(N)
    q = materialize((one * r, one * s, one * 0, z, np.zeros_like(z)))
    return mirror(q) if back else q


def free(back):
    q = np.zeros((2, 2, N))
    q[:, :, N // 2] = np.array([[2 + F, 1 - 2 * F], [2 - F, 1 + 2 * F]]) / D
    if back:
        q = q[:, ::-1].copy()
        q[:, 0] *= -1
    return q


def measure(q):
    p = (q * q).sum(1)
    centers = (p @ J) / p.sum(1)
    return [
        float(centers[0] - centers[1]),
        float(np.linalg.norm(q[0] - q[1])),
        float(np.linalg.norm(p[0] - p[1])),
    ]


def invariants(q):
    return np.array([[np.sum(z * z), *ordinary(z), velocity(z)] for z in q])


def trial(st, back):
    sign = -1 if back else 1
    pair = [launch(site, back) for site in (0, 8)]
    q = free(back)
    rows = []
    events = []
    floor = 1.0
    for t in range(1025):
        for k, v in enumerate(pair):
            floor = min(floor, float(v[:, :22].min()))
            h = v[:, 22]
            if h.any():
                require(
                    t == 1
                    and np.count_nonzero(h) == 1
                    and abs(h[N // 2 + 8 * k * sign] - F) < 1e-14,
                    "event",
                )
                events.append([k, t, float(h.max())])
        if t % 2 == 0:
            a = np.stack([wave(v[:, :8]) / P for v in pair])
            a[:, :, J % 2 == t // 2 % 2] = 0
            if not t:
                first = invariants(a)
            else:
                row = {
                    "t": t,
                    "native": measure(a),
                    "free": measure(q),
                    "wave_error": float(abs(q - a).max()),
                }
                if t in (2, 4, 16, 64, 256, 512, 1024):
                    row["invariants"] = invariants(a).tolist()
                    print(back, t, row["native"], row["free"], flush=True)
                rows.append(row)
                q = np.stack([transport(z) for z in q])
        if t < 1024:
            pair = [st.step(v.ravel()).reshape(v.shape) for v in pair]
    require(len(events) == 2 and floor > 0, "active")
    return {
        "mirror": back,
        "events": events,
        "guard": floor,
        "initial": first.tolist(),
        "rows": rows,
    }


def run():
    _, st = rule(N, "base")
    rows = []
    for back in (False, True):
        rows.append(trial(st, back))
        write(
            "flash_offset",
            {
                "first": 16 * F / (5 * (1 + F**2)),
                "limit": 2 * F / (1 + F**2),
                "distance": 2 * F / np.sqrt(1 + F**2),
                "rows": rows,
            },
        )


if __name__ == "__main__":
    run()
