"""Finite batch on uniform references and cold field. No imported mode data."""

import numpy as np

from .timing import fixed
from .two_bank import C, T, write


def seeds():
    rng = np.random.default_rng(78324)
    for name, m, both in [
        ("single", 1, False),
        ("pair", 2, False),
        ("four", 4, False),
        ("disorder", 7, False),
        ("mixed", 5, True),
    ]:
        for k in range(6):
            shape = (2, m)
            theta = rng.uniform(-np.pi, np.pi, shape)
            weights = (
                rng.uniform(0.45, 1.0, shape)
                if name in ("disorder", "mixed")
                else np.ones(shape)
            )
            if not both:
                weights[1] = 0
            for amp in (0.45, 0.95):
                for phase in ("random", "aligned"):
                    q = amp * weights * np.exp(1j * (theta if phase == "random" else 0))
                    yield {
                        "name": name,
                        "k": k,
                        "amp": amp,
                        "phase": phase,
                        "x": q.real.tolist(),
                        "y": q.imag.tolist(),
                    }


def prepare(seed, n):
    z = np.zeros((2, n), complex)
    q = np.array(seed["x"]) + 1j * np.array(seed["y"])
    i = n // 2 - q.shape[1] // 2
    z[:, i : i + q.shape[1]] = q
    return z


def classes(a, b, t):
    j = 2 * np.arange(a.shape[-1])
    return np.stack(
        [
            np.sum(abs(a[..., (j - t) % 4 == i]) ** 2, axis=-1)
            + np.sum(abs(b[..., (j - 1 - t) % 4 == i]) ** 2, axis=-1)
            for i in range(4)
        ],
        axis=-1,
    )


def step(state, turn):
    r, s, h, a, b = state
    tau, c = float(T), float(C)
    u, v = 1.2 * r - tau, 1.2 * s - tau
    l = lambda q: np.roll(q, 1, -1)
    d = lambda q: np.roll(q, -1, -1)
    rn = 10 * s * (1 + h * h) / (c + 50 * v * (1 + h * h) + 40 * v * h)
    sn = 40 * l(r) * d(r) / (c + 152 * l(u) * d(u))
    adj = l(h) + d(h)
    hn = np.maximum(0, (adj + 16 * r * r * abs(a) ** 2) / (c + adj + 32 * u * u) - tau)
    an = b * (1 + 1j * turn * h) / (1 - 1j * turn * h)
    bn = (0.6 + 0.8j) * (l(a.real) + 1j * d(a.imag))
    return rn, sn, hn, an, bn


def batch(inputs, turn):
    n = 384
    a, b = np.stack([prepare(q, n) for q in inputs], axis=1)
    _u, r, _v, s = fixed(0)
    h = np.zeros_like(a.real)
    state = r + h, s + h, h, a, b
    init = classes(a, b, 0)
    total = init.sum(1)
    pos = np.arange(n) - n // 2
    bad = np.full(len(a), -1)
    error = np.zeros(len(a))
    trace = []
    for t in range(177):
        r, s, h, a, b = state
        for mag, signal in ((r, a), (s, b)):
            high = np.maximum(abs(signal.real), abs(signal.imag))
            failed = (1.2 * mag - float(T) <= mag * np.maximum(1.0, high)).any(axis=1)
            bad[(bad < 0) & failed] = t
        if t % 8 == 0:
            error = np.maximum(error, abs(classes(a, b, t) - init).max(1))
            p = (abs(a) ** 2 + abs(b) ** 2) / total[:, None]
            sums = np.pad(np.cumsum(p, axis=1), ((0, 0), (1, 0)))
            best = sums[:, 17:] - sums[:, :-17]
            trace.append(
                np.stack(
                    [
                        p[:, abs(pos) <= 8].sum(1),
                        best.max(1),
                        best.argmax(1) + 8 - n // 2,
                        (p * pos).sum(1),
                        p.max(1),
                    ],
                    axis=1,
                )
            )
        if t < 176:
            state = step(state, turn)
    logs = []
    for i, row in enumerate(np.stack(trace, axis=1)):
        late = row[-9:]
        logs.append(
            {
                "guard": int(bad[i]),
                "class_error": float(error[i]),
                "classes": init[i].tolist(),
                "total": float(total[i]),
                "late": float(late[:, 0].min()),
                "best": float(late[:, 1].min()),
                "log": row.tolist(),
            }
        )
    return logs


def run():
    data = list(seeds())
    for key, turn in [("negative", -1), ("positive", 1), ("free", 0)]:
        for i in range(0, len(data), 24):
            sample = data[i : i + 24]
            for row, obs in zip(sample, batch(sample, turn), strict=True):
                row[key] = obs
            print(
                key,
                sample[0]["name"],
                sum(q[key]["guard"] < 0 for q in sample),
                max(q[key]["late"] for q in sample),
                flush=True,
            )
    write("cold_screen", {"rows": data})


if __name__ == "__main__":
    run()
