"""Weight-seven perturbation panel and ambiguity of the emitted field."""

import numpy as np

from .capacity import OUT, write
from .medium import build, decode, encode, start
from .medium_response import project
from .medium_trials import step


def probe(n, m, h=0.04):
    return build(n, m, square=7)[1], start(n, m, h, square=7)


def panel():
    logs = []
    for m in (-1, 1):
        for n in (16, 64):
            st, s = probe(n, m)
            for mode in ("reference", "wave", "phase", "long", "alternating"):
                v = s.copy()
                eps = 1e-5
                if mode == "long":
                    v[3] += eps * np.cos(2 * np.pi * np.arange(n) / n)
                if mode == "alternating":
                    v[1, ::2] += eps
                    v[1, 1::2] -= eps
                if mode == "reference":
                    v[1, 0] += eps
                if mode == "wave":
                    v[3, 0] += eps
                if mode == "phase":
                    v[4, 0] += eps
                z = encode(v)
                history = []
                fail = None
                for t in range(1, 4097):
                    z = step(st, z)
                    if z[:, :20].min() <= 0:
                        fail = t
                        break
                    if t in (16, 64, 256, 512, 1024, 2048, 4096):
                        _u, r, w, h = project(z)
                        f = abs(np.fft.rfft(h - h.mean())) / n
                        history.append(
                            [
                                t,
                                float(np.ptp(r)),
                                float(np.ptp(w)),
                                float(np.ptp(h)),
                                int(f.argmax()),
                                float(f.max()),
                            ]
                        )
                print(m, n, mode, fail, history[-1], flush=True)
                logs.append(
                    {"m": m, "n": n, "mode": mode, "fail": fail, "history": history}
                )
    write("medium_seven", logs)


def energy(z, w, a, b):
    old = np.array(decode(z)[3:5])
    new = np.array(decode(w)[3:5])
    plus = np.roll(old, -1, axis=1)
    minus = np.roll(old, 1, axis=1)
    return float(
        (
            (new - a * (plus + minus) / 2) ** 2
            + (a * (plus - minus) / 2) ** 2
            + (b * old) ** 2
        ).sum()
        / 2
    )


def control():
    rows = []
    for m in (-1, 1):
        st, s = probe(16, m)
        alt = (-1.0) ** np.arange(16)

        def radial(delta, st=st, s=s, alt=alt):
            v = s.copy()
            v[[0, 1, 3, 5]] += delta[:, None] * alt
            return project(step(st, encode(v))) @ alt / 16

        d = 1e-6 * np.eye(4)
        M = np.array([(radial(e) - radial(-e)) / 2e-6 for e in d]).T
        rho = float(abs(np.linalg.eigvals(M)).max())
        u = encode(s)
        s[3:5] *= np.tile([1, 1, -1, -1], 4)
        z = encode(s)
        c = 6 + 1j * (8 + 2 * m * 0.04)
        a, b = c.real / abs(c), c.imag / abs(c)
        N = float(np.sum(s[3:5] ** 2))
        err = 0.0
        for t in range(1024):
            w, v = step(st, u), step(st, z)
            eu = energy(u, w, a, b) / N
            ez = energy(z, v, a, b) / N
            err = max(
                err,
                abs(eu - b * b),
                abs(ez - 1),
                float(abs(project(z) - project(u)).max()),
                float(abs(z[:, :8] - u[:, :8]).max()),
            )
            u, z = w, v
        print(m, rho, eu, ez, err, flush=True)
        rows.append({"m": m, "rho": rho, "uniform": eu, "stripe": ez, "error": err})
    write("medium_seven_control", rows)


if __name__ == "__main__":
    OUT.mkdir(parents=True, exist_ok=True)
    control()
    panel()
