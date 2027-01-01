"""Paired negative clock with prepared, real, finite gap vectors. No incident scattering."""

import numpy as np
from scipy.optimize import least_squares

from .fabric_freeze import ROOT, pinned
from .gap_mode import expected, fixed, require, rule, source, write
from .gap_probe import inject
from .gap_recoil import materialize, step

N = 1536
J = np.arange(N) - N // 2
END = 1025


def trials():
    d = pinned(
        ROOT / "work/geodesic_correspondence/boundport/trial.json",
        "21c38ccadc26373b4f4c57fb2da2c1d0ef246994b9f51c5a55487c0d1057fb09",
    )
    vec = []
    for parity, _, values in d:
        z = np.zeros((2, N))
        z[:, N // 2 - 112 + parity : N // 2 + 112 : 2] = (
            np.array(values).reshape(-1, 2).T
        )
        vec.append(z / np.linalg.norm(z))
    return vec


def init(z):
    bank = np.zeros((8, N, 4))
    bank[:, :, 0] = fixed(0)[1]
    bank[:, N // 2 - 64 : N // 2 + 64] = source()
    v = expected(bank, 0)
    inject(v, z, 1.0)
    from .gap_release import wave

    return (
        (v[:, 0] - v[:, 1]) / 2,
        (v[:, 8] - v[:, 9]) / 2,
        v[:, 22],
        wave(v[:, :8]),
        wave(v[:, 8:16]),
    )


def evolve(z, st=None):
    q = init(z)
    samples = []
    flux = 0.0
    gross = 0.0
    worst = 0.0
    for t in range(END + 1):
        if st and t in (0, 504, 1008):
            native = materialize(q)[N // 2 - 128 : N // 2 + 128].copy()
        if st and t % 504 < 16:
            if t % 504:
                native = st.step(native.ravel()).reshape(native.shape)
            worst = max(
                worst,
                float(
                    abs(
                        native[16:-16] - materialize(q)[N // 2 - 112 : N // 2 + 112]
                    ).max()
                ),
            )
        r, s, h, a, b = q
        require(
            max(abs(a).max(), abs(b).max()) < 1.19 and min(r.min(), s.min()) > 0.01,
            "active",
        )
        if t == 1:
            require(abs(a - z).max() < 1e-14, "preimage")
        if t % 8 == 1:
            p = (a * a).sum(0)
            samples.append((p, h, b, flux, gross))
        if t % 2 and t < END:
            right = a[0, N // 2 + 32] ** 2
            left = a[1, N // 2 - 32] ** 2
            flux += left + right - a[0, N // 2 - 33] ** 2 - a[1, N // 2 + 33] ** 2
            gross += left + right
        q = step(q)
    require(worst < 1e-12, "native")
    return samples, worst


def fit(y, angles):
    k = np.arange(len(y))

    def solve(f):
        A = np.stack(
            [
                np.ones(len(k)),
                np.cos(k * f[0]),
                np.sin(k * f[0]),
                np.cos(k * f[1]),
                np.sin(k * f[1]),
            ],
            axis=1,
        )
        c = np.linalg.lstsq(A, y, rcond=None)[0]
        return np.hypot(c[1::2], c[2::2]), A @ c - y

    f = np.array([angles[0] - angles[1], 2 * np.pi - sum(angles)])
    opt = least_squares(lambda w: solve(w)[1], f)
    amp, res = solve(opt.x)
    return {
        "period": (16 * np.pi / opt.x).tolist(),
        "amp": amp.tolist(),
        "residual": float(abs(res).max()),
        "fixed": solve(f)[0].tolist(),
    }


def run():
    vec = trials()
    _, st = rule(256, "base")
    angles = [
        [2.999036706824602, 2.6664655894852185],
        [2.99913798813848, 2.666711948801773],
    ]
    base, _ = evolve(0 * vec[0])
    rows = []
    for e in (0.01, 0.005, 0.0025):
        for i, j in ((0, 1), (2, 3), (0, 3)):
            logs = []
            for w in (vec[i], vec[j], vec[i] + vec[j], vec[i] - vec[j]):
                v = w * e / np.linalg.norm(w)
                seq, error = evolve(v, st if e == 0.005 else None)
                data = []
                for (p, h, b, flux, gross), (_, h0, b0, *_) in zip(
                    seq, base, strict=True
                ):
                    outside = p[abs(J) > 32].sum()
                    require(
                        abs(outside - seq[0][0][abs(J) > 32].sum() - flux) < 1e-14
                        and abs(p.sum() / e**2 - 1) < 1e-9,
                        "continuity",
                    )
                    data.append(
                        [
                            J @ p / p.sum(),
                            abs(h - h0).max(),
                            abs(b - b0).max(),
                            outside / e**2,
                            flux / e**2,
                            gross / e**2,
                        ]
                    )
                logs.append({"data": np.array(data).tolist(), "error": error})
                if len(logs) == 3:
                    plus = seq
            half = (
                np.array(logs[2]["data"])[:, 0] - np.array(logs[3]["data"])[:, 0]
            ) / 2
            diff = np.array(
                [
                    [abs(a - b).max() for a, b in zip(u[:3], v[:3], strict=True)]
                    for u, v in zip(plus, seq, strict=True)
                ]
            )
            fitrow = fit(half, angles[i // 2]) if i // 2 == j // 2 else None
            print(e, i, j, fitrow, abs(half).max(), diff.max(0), flush=True)
            rows.append(
                {
                    "e": e,
                    "i": i,
                    "j": j,
                    "logs": logs,
                    "fit": fitrow,
                    "diff": diff.tolist(),
                }
            )
    write("bound_beat", {"rows": rows})


if __name__ == "__main__":
    run()
