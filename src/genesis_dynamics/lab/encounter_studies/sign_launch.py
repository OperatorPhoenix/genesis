"""A self-maintained turn and matched perturbations. h is never clamped."""

import numpy as np

from .two_bank import OUT, C, F, T, build, encode, pack, require, wave, write

H = F(1, 65536)


def values(r, H=H):
    u = F(6, 5) * r - T
    s = 40 * r * r / (C + 152 * u * u)
    v = F(6, 5) * s - T
    a = 10 * s * (1 + H * H) / (C + 50 * v * (1 + H * H) + 40 * v * H)
    k = ((H + T) * (C + 2 * H + 32 * u * u) - 2 * H) / 16
    return a - r, u, s, v, k


def start(n):
    l, h = F(13, 100), F(15, 100)
    require(values(l)[0] > 0 > values(h)[0], "fixed point")
    for _ in range(80):
        mid = (l + h) / 2
        if values(mid)[0] > 0:
            l = mid
        else:
            h = mid
    _, u, s, v, k = map(float, values(mid))
    r = float(mid)
    phi = np.sqrt(k) / r
    require(0 < phi < 1 and u > r and v > s, "rails")

    def block(a, b, x, y):
        return encode(*(np.full(n, w) for w in (a, b, b * phi * x, b * phi * y)))

    return pack(block(u, r, 1.0, 0.0), block(v, s, 0.6, 0.8), np.full(n, float(H))), [
        str(l),
        str(h),
    ]


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 16
    csr, st = build(n)
    z, bracket = start(n)
    a = wave(z[:, :8])
    power = float(a[:, 0] @ a[:, 0])
    logs = []
    for kind, eps in [("base", 0.0)] + [
        (name, e)
        for name in ("global", "local", "field", "random")
        for e in (1e-9, 1e-6)
    ]:
        v = z.copy()
        if kind in ("global", "local"):
            v[: n if kind == "global" else 1, 4:6] += np.array([eps, -eps])
        if kind == "field":
            v[0, 22] += eps
        if kind == "random":
            v += np.random.default_rng(948).uniform(-eps, eps, v.shape)
        directions = []
        snaps = []
        worst = 0.0
        minimum = 1.0
        zero = None
        for t in range(2049):
            h = v[:, 22]
            minimum = min(minimum, float(v[:, :22].min()))
            if zero is None and min(h) <= 0:
                zero = t
            p = wave(v[:, :8])
            if t in (0, 2, 4):
                directions.append((p[:, 0] / np.sqrt(power)).tolist())
            change = float(abs(h - float(H)).max())
            worst = max(worst, change)
            if t in (0, 1, 2, 16, 128, 512, 2048):
                snaps.append(
                    [
                        t,
                        change,
                        float(np.ptp(h)),
                        float(abs((p * p).sum(0) - power).max()),
                        float(min(h)),
                    ]
                )
            if t < 2048:
                v = st.step(v.ravel()).reshape(v.shape)
        if kind == "base":
            det = np.linalg.det(
                np.array([[x * x, 2 * x * y, y * y] for x, y in directions])
            )
            require(
                abs(det) > 0.1 and worst < 1e-13 and minimum > 0, "three directions"
            )
            print(z[0], directions, det, flush=True)
        print(kind, eps, worst, zero, snaps[-1], flush=True)
        logs.append(
            {
                "kind": kind,
                "eps": eps,
                "directions": directions,
                "snaps": snaps,
                "worst": worst,
                "zero": zero,
                "minimum": minimum,
            }
        )
    write(
        "sign_launch",
        {
            "csr": csr.csr_sha256,
            "bracket": bracket,
            "site": z[0].tolist(),
            "logs": logs,
        },
    )


if __name__ == "__main__":
    run()
