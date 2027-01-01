"""Finite slow incidence. Exact active-sector equations evaluated in binary64."""

import numpy as np

from .gap_floquet import spectrum
from .gap_mode import (
    C,
    T,
    encode,
    expected,
    fixed,
    pack,
    require,
    rule,
    source,
    transport,
    wave,
    write,
)
from .gap_probe import inject, turn
from .velocity_bound import apply

N = 12288
J = np.arange(N) - N // 2
END = 10880
c, tau = float(C), float(T)


def launch():
    s = J + 135
    k = 0.1
    omega = np.arccos(0.6 * np.cos(k))
    ratio = (np.sin(omega) - 0.6 * np.sin(k)) / 0.8
    env = np.where((abs(s) < 96) & (J % 2 == 1), np.cos(np.pi * s / 192) ** 2, 0.0)
    return env * np.stack([np.cos(k * s), -ratio * np.sin(k * (s - 1))])


def initial(e, quiet):
    bank = np.zeros((8, N, 4))
    bank[:, :, 0] = fixed(0)[1]
    if not quiet:
        bank[:, N // 2 - 64 : N // 2 + 64] = source()
    v = expected(bank, 0)
    inject(v, launch(), e)
    return (
        (v[:, 0] - v[:, 1]) / 2,
        (v[:, 8] - v[:, 9]) / 2,
        v[:, 22],
        wave(v[:, :8]),
        wave(v[:, 8:16]),
    )


def step(q):
    r, s, h, a, b = q
    u = 1.2 * r - tau
    v = 1.2 * s - tau
    near = np.roll(h, 1) + np.roll(h, -1)
    rn = 10 * s * (1 + h * h) / (c + 50 * v * (1 + h * h) + 40 * v * h)
    sn = (
        40 * np.roll(r, 1) * np.roll(r, -1) / (c + 152 * np.roll(u, 1) * np.roll(u, -1))
    )
    hn = np.maximum(
        0, (near + 16 * r * r * (a * a).sum(0)) / (c + near + 32 * u * u) - tau
    )
    return rn, sn, hn, turn(b, -h), transport(a)


def materialize(q):
    r, s, h, a, b = q
    return pack(
        encode(1.2 * r - tau, r, *(r * a)), encode(1.2 * s - tau, s, *(s * b)), h
    )


def native(q, st):
    sl = slice(N // 2 - 128, N // 2 + 128)
    v = materialize(q)[sl].copy()
    worst = 0.0
    for _ in range(32):
        v = st.step(v.ravel()).reshape(v.shape)
        q = step(q)
        worst = max(worst, float(abs((v - materialize(q)[sl])[32:-32]).max()))
    require(worst < 1e-12, "local native")
    return worst


def measure(z):
    p = (z * z).sum(0)
    return np.array(
        [
            p.sum(),
            (z.T * apply(z.T, 0.6)).sum(),
            J @ p,
            *[p[mask].sum() for r in (24, 48, 96) for mask in (J < -r, J > r)],
        ]
    )


def split_v(z):
    vals = []
    for mask in (J < -24, abs(J) <= 24, J > 24):
        w = z.T * mask[:, None]
        vals.append(float((w * apply(w, 0.6)).sum()))
    return vals


def run():
    sites, _, lam, v = spectrum(960, 1)
    w = launch()[:, sites + N // 2 - 480].T.ravel()
    seed = float(
        np.linalg.norm(v[:, abs(np.angle(lam)) > 2.58].conj().T @ w) ** 2 / (w @ w)
    )
    print("seed", seed, flush=True)
    csr, st = rule(256, "base")
    runs = []
    for quiet, e in (
        (False, 0.0),
        (True, 0.001),
        (True, 0.0005),
        (False, 0.001),
        (False, 0.0005),
    ):
        q = initial(e, quiet)
        logs = []
        checks = []
        edge = 0.0
        for t in range(END + 1):
            r, s, h, a, b = q
            require(
                max(abs(a).max(), abs(b).max()) < 1.19 and min(r.min(), s.min()) > 0.01,
                "active",
            )
            edge = max(edge, float(h[abs(J) >= 24].max()))
            if quiet:
                require(not h.any(), "quiet emission")
            if t % 160 == 0:
                logs.append(
                    {
                        "t": t,
                        "src": measure(a).tolist(),
                        "probe": measure(b).tolist(),
                        "split": split_v(b),
                        "h": float(h.max()),
                    }
                )
            if not quiet and e and t in (0, 3680, 5600, 10848):
                checks.append(native(q, st))
            q = step(q)
        require(edge == 0 and END // 2 + 232 < N // 2, "separation")
        print(quiet, e, edge, logs[-1], checks, flush=True)
        runs.append(
            {"quiet": quiet, "e": e, "edge": edge, "logs": logs, "native": checks}
        )
        write("gap_recoil", {"csr": csr.csr_sha256, "seed": seed, "runs": runs})


if __name__ == "__main__":
    run()
