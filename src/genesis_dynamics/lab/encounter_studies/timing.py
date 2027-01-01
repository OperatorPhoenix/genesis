"""Two alternating angular responses in the autonomous native product23 world."""

import numpy as np

from .sign_launch import values
from .two_bank import OUT, C, T, build, encode, pack, require, wave, write

H = 1 / 256
N = 80


def fixed(field):
    a, b = 0.13, 0.15
    for _ in range(56):
        r = (a + b) / 2
        diff, u, s, v, _ = values(r, field)
        if diff > 0:
            a = r
        else:
            b = r
    require(abs(diff) < 2e-15, "reference")
    return np.array([float(u), r, float(v), float(s)])


def setup():
    L = H
    for _ in range(24):
        u = fixed(L)[0]
        L = float(2 * H / (C + 2 * H + 32 * u * u) - T)
    a, b = fixed(H), fixed(L)
    u, r = a[:2]
    phi = np.sqrt(float(((H + T) * (C + 2 * L + 32 * u * u) - 2 * L) / 16)) / r
    return L, a, b, phi


def rotate(h):
    return (1 + 1j * h) / (1 - 1j * h)


def walk(p, h):
    return rotate(h) * (0.6 + 0.8j) * (np.roll(p.real, 1) + 1j * np.roll(p.imag, -1))


def trial(st, L, a, b, phi, eps, local):
    ones = np.ones(N)
    seed = (np.arange(N) == N // 2).astype(float) if local else ones

    def bank(u, r, x):
        return encode(u * ones, r * ones, r * x, 0 * ones)

    z = pack(bank(*a[:2], phi * ones), bank(*b[2:], eps * seed), ones * L)
    traces = []
    fields = []
    pred = wrong = rotate(L) * seed
    bg = src = 0.0
    for t in range(66):
        require(z.min() > 0, "positive")
        odd = t % 2
        aa, bb = (b, a) if odd else (a, b)
        ref = np.r_[aa[:2], bb[2:]]
        bg = max(
            bg,
            float(
                abs(
                    z[:, [0, 1, 8, 9]].reshape(N, 2, 2)
                    - np.stack((ref[::2] + ref[1::2], ref[::2] - ref[1::2]), axis=1)
                ).max()
            ),
        )
        fields.append(z[:, 22].copy())
        p = np.array([1, 1j]) @ wave(z[:, :8])
        if odd:
            if eps:
                out = p / eps
                traces.append(
                    [
                        t,
                        float(np.linalg.norm(out - pred)),
                        float(np.linalg.norm(out - wrong)),
                        float(np.sum(abs(out) ** 2)),
                        float(np.angle(out.sum() / seed.sum())),
                    ]
                )
                pred, wrong = walk(pred, L), walk(wrong, H)
        else:
            src = max(
                src, float(abs(p / phi - ((0.6 + 0.8j) * rotate(H)) ** (t // 2)).max())
            )
        if t < 65:
            z = st.step(z.ravel()).reshape(z.shape)
    return {
        "eps": eps,
        "local": local,
        "reference": bg,
        "source": src,
        "trace": traces,
    }, np.array(fields)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    L, a, b, phi = setup()
    csr, st = build(N)
    base, f = trial(st, L, a, b, phi, 0, False)
    base["field"] = float(abs(f - np.tile([L, H], 33)[:, None]).max())
    print(
        L,
        phi,
        np.angle((0.6 + 0.8j) * rotate(H)),
        np.angle((0.6 + 0.8j) * rotate(L)),
        base,
    )
    require(max(base["field"], base["reference"], base["source"]) < 1e-12, "cycle")
    rows = []
    for local in [False, True]:
        for eps in (0.001, 0.0005, 0.00025, 0.000125):
            row, g = trial(st, L, a, b, phi, eps, local)
            delta = abs(f - g).max(axis=1)
            row["field"] = delta.tolist()
            row["slope"] = float(delta[2] / eps**2)
            end = row["trace"][-1]
            row["turn"] = row["trace"][1][4] - row["trace"][0][4]
            require(
                abs(row["slope"] - 16 * b[1] ** 2 / (float(C) + 2 * H + 32 * b[0] ** 2))
                < 2e-9,
                "quadratic response",
            )
            require(
                abs(row["turn"] - np.angle((0.6 + 0.8j) * rotate(L))) < eps**2,
                "measured turn",
            )
            if eps < 0.001:
                require(
                    3.9 < rows[-1]["trace"][-1][1] / end[1] < 4.1, "normalized slope"
                )
            print(row["turn"])
            print(local, eps, row["slope"], delta.max(), end)
            require(delta[1] < 1e-14 and end[1] < end[2] / 10, "timing")
            rows.append(row)
    write(
        "timing",
        {
            "csr": csr.csr_sha256,
            "H": H,
            "L": L,
            "phi": phi,
            "A": a.tolist(),
            "B": b.tolist(),
            "base": base,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    run()
