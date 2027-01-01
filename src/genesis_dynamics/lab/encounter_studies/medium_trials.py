"""Measured response on a prescribed ring, including full and shunt-only controls."""

import numpy as np

from .capacity import OUT, write
from .medium import build, check_exact, decode, encode, start


def step(st, z):
    return st.step(z.ravel()).reshape(z.shape)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    exact = check_exact()
    logs = []
    n = 32
    for m in (-1, 1):
        csr, st = build(n, m)
        for h in (0.01, 0.04, 0.2, 0.3):
            initial = start(n, m, h)
            base = encode(initial)
            T = 1024 if h == 0.04 else 256
            history = [base]
            error = 0
            c = 6 + 1j * (8 + 2 * m * h)
            c /= abs(c)
            for t in range(1, T + 1):
                history.append(step(st, history[-1]))
                u, p, q, x, y, f = decode(history[-1])
                error = max(
                    error,
                    float(
                        max(
                            abs(f - h).max(),
                            abs(u - initial[0]).max(),
                            abs(p + 1j * q - initial[1] * c**t).max(),
                            abs(x + 1j * y - initial[3] * c**t).max(),
                        )
                    ),
                )
            print("base", m, h, error, flush=True)
            logs.append({"m": m, "h": h, "csr": csr.csr_sha256, "error": error})
            if h != 0.04:
                continue
            for name in (
                "wave",
                "field",
                "reference",
                "phase",
                "wave_phase",
                "mean",
                "random",
            ):
                for eps in (1e-7, 0.005):
                    s = initial.copy()
                    if name == "phase" or name == "wave_phase":
                        i = 1 if name == "phase" else 3
                        a = s[i, 0]
                        s[i, 0] = a * np.cos(eps)
                        s[i + 1, 0] = a * np.sin(eps)
                    elif name != "random":
                        s[
                            {"wave": 3, "field": 5, "reference": 1, "mean": 0}[name], 0
                        ] += eps
                    z = encode(s)
                    if name == "random":
                        z += np.random.default_rng(885).uniform(-eps, eps, z.shape)
                    snapshots = []
                    first = None
                    minrail = 1.0
                    for t in range(1, T + 1):
                        z = step(st, z)
                        minrail = min(minrail, float(z[:, :20].min()))
                        if minrail <= 0 and first is None:
                            first = t
                        if t in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024):
                            u, p, q, x, y, f = decode(z)
                            _, a, b, d, e, _ = decode(history[t])
                            snapshots.append(
                                [
                                    t,
                                    float(abs(f - h).max()),
                                    float(abs(np.hypot(p, q) - initial[1]).max()),
                                    float(abs(np.hypot(x, y) - initial[3]).max()),
                                    float(abs(p + 1j * q - (a + 1j * b)).max()),
                                    float(abs(x + 1j * y - (d + 1j * e)).max()),
                                    float(abs(f[n // 2] - h)),
                                ]
                            )
                    logs.append(
                        {
                            "m": m,
                            "kind": name,
                            "eps": eps,
                            "exit": first,
                            "minrail": minrail,
                            "snaps": snapshots,
                        }
                    )
                    print(
                        m, name, eps, first, np.round(snapshots[-1][1:], 8), flush=True
                    )
    write("medium", {"exact": exact, "logs": logs})


if __name__ == "__main__":
    run()
