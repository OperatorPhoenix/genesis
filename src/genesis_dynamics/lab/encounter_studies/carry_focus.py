"""Preimage preparation only. Autonomous Carry12 moments and stream readouts."""

import numpy as np

from .carry_blind import OUT, F, R, U, build, exact, native, pack, read, require, write
from .product import transport


def preimage():
    z = np.full((2, 128), F(0), object)
    z[:, 64] = [F(1, 50), F(3, 50)]
    for _ in range(24):
        x, y = z
        prior = np.stack(
            (np.roll((3 * x + 4 * y) / 5, -1), np.roll((-4 * x + 3 * y) / 5, 1))
        )
        require((transport(prior) == z).all(), "preimage")
        z = prior
    return z


def trial(st, z):
    size = z.shape[1]
    q = np.array(pack([U] * size, [R] * size, *z), float)
    sites = np.arange(size) - size // 2
    logs = []
    signs = np.array([1.0, -1.0])
    for t in range(-24, 25):
        a = read(q)
        # Read from this frame only, including the final endpoint.
        b = transport(a)
        n, h, p = native(a, b)[0]
        N, E, P = n.sum(), h.sum(), p.sum()
        K = E - 0.64 * N
        G = E * K - P * P
        B = p @ sites
        M = h @ (sites**2)
        var = M / E - (h @ sites / E) ** 2
        avg = (np.roll(a, 1, 1) + np.roll(a, -1, 1)) / 2
        grad = 0.3 * (np.roll(a, -1, 1) - np.roll(a, 1, 1))
        time = b - 0.6 * avg
        stream = np.stack(
            [
                ((time - w * grad / 0.6) ** 2 + 0.64 * avg**2).sum(axis=0) / 4
                for w in signs
            ]
        )
        weights = stream.sum(axis=1)
        require(
            abs(weights - (E + signs * P / 0.6) / 2).max() < 1e-14
            and q.min() > 0
            and max(abs(h[[0, -1]])) < 1e-24,
            "sector",
        )
        centers = stream @ sites / weights
        logs.append(
            [
                t,
                N,
                E,
                P,
                K,
                G,
                B,
                M,
                var,
                *centers,
                n[size // 2] / N,
                a[0, size // 2],
                a[1, size // 2],
                max(n) / N,
            ]
        )
        if t < 24:
            q = st.step(q)
            require(abs(read(q) - b).max() < 1e-14, "walk")
    rows = np.array(logs)
    t, n, e, p, k, g, b, m, var, plus, minus, *_ = rows.T
    errors = [
        max(abs(np.diff(m) - 2 * b[:-1] - k[:-1])),
        max(abs(np.diff(b) - k[:-1])),
        max(abs(np.diff(var, 2) - 2 * g[1:-1] / e[1:-1] ** 2)),
        max(
            abs(
                np.diff(plus - minus)
                - 2 * g[:-1] / (0.6 * (e[:-1] ** 2 - (p[:-1] / 0.6) ** 2))
            )
        ),
    ]
    print(rows[[0, 24, -1]], errors)
    require(max(errors) < 1e-10, "moment identities")
    return rows, errors


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = build(128)
    z = preimage()
    cut = z.copy()
    cut[:, 65:] *= -1
    require(((z * z).sum(axis=0) == (cut * cut).sum(axis=0)).all(), "power control")
    rows, err = trial(st, z)
    larger, wide = build(160)
    control, other = trial(wide, np.pad(cut, ((0, 0), (16, 16))))
    require(
        abs(rows[:, 2] - 0.00328).max() < 1e-14 and abs(rows[:, 3]).max() < 1e-14, "EP"
    )
    require(
        abs(rows[:, 8] - rows[24, 8] - 9 * rows[:, 0] ** 2 / 41).max() < 1e-10, "focus"
    )
    require(
        abs(np.diff(rows[:, 9:11], axis=0) - np.array([15, -15]) / 41).max() < 1e-10,
        "streams",
    )
    require(
        abs(rows[24, 12:14] - [0.02, 0.06]).max() < 1e-14
        and control[:, 14].max() < 0.999,
        "focus cut",
    )
    j = np.stack((-z[1], z[0]))

    def sums(w):
        return exact(w, 1).sum(axis=1)

    k = 1 - sums(z + j)[2] / sums(j)[2]
    changed = z + k * j
    require(
        sums(z)[2] == 0
        and (sums(changed) == (1 + k * k) * sums(z)).all()
        and ((changed**2).sum(axis=0) == (1 + k * k) * (z**2).sum(axis=0)).all(),
        "matched totals",
    )
    matched, matched_errors = trial(
        wide, np.pad(changed.astype(float) / np.hypot(1, float(k)), ((0, 0), (16, 16)))
    )
    require(
        abs(trial(wide, np.pad(z, ((0, 0), (16, 16))))[0] - rows).max() < 1e-10,
        "padding",
    )
    require(
        matched[:, 14].max() < 0.999
        and abs(rows[:, 8] - (625 / 1681 + 9 * rows[:, 0] ** 2 / 41)).max() < 1e-10,
        "distinct focus",
    )
    write(
        "carry_focus",
        {
            "k": str(k),
            "wide": larger.csr_sha256,
            "matched": matched.tolist(),
            "matched_errors": matched_errors,
            "csr": csr.csr_sha256,
            "columns": [
                "t",
                "N",
                "E",
                "P",
                "K",
                "G",
                "B",
                "M2",
                "var",
                "plus",
                "minus",
                "center_fraction",
                "x0",
                "y0",
                "peak_fraction",
            ],
            "rows": rows.tolist(),
            "errors": err,
            "cut": control.tolist(),
            "cut_errors": other,
        },
    )


if __name__ == "__main__":
    run()
