"""Open dark walk, first-boundary normalization. Adjoint weights from finite nominal derivative."""

import json

import numpy as np

from .dark_force import c, raw, refine, require, restored, start, step, tau, write
from .plane import OUT


def weights(n):
    L, beta = refine(n)
    L = L[:, 0]
    clock = [raw(start(n))]
    for _ in range(8):
        clock.append(step(clock[-1]))
    out = np.zeros((4, 39))
    angles = []
    for k, m in enumerate((2, 4, 6, 8)):
        r, _, h, *_ = clock[m - 1]
        coeff = (
            16
            * r
            * r
            / (c + np.roll(h, 1) + np.roll(h, -1) + 32 * (1.2 * r - tau) ** 2)
        )
        a, b, H, x, y = clock[m]
        require(
            np.array_equal(np.flatnonzero(H > 0), n // 2 + np.arange(-19, 20)),
            "active h",
        )
        angles.append(-2 * np.arctan(H[n // 2 - 19 : n // 2 + 20]))
        for i in range(39):
            j = n // 2 + i - 19
            d = H.astype(complex)
            d[j] += 1j * 1e-20 * coeff[j]
            q = a, b, d, x, y
            for _ in range(m, 8):
                r = q[0]
                q = step(q)
            out[k, i] = restored(q, r, 8).imag @ L * 1e20
    return beta[0], out, np.array(angles)


def spectrum(q):
    a, b, cross = q
    return np.linalg.eigvalsh([[a, 0.5 * cross], [0.5 * cross, b]])


def run(blocks=6144):
    small, base, _ = weights(128)
    beta, w, angle = weights(256)
    require(abs(beta - small) < 1e-10, "growth")
    # Pack independent real launches in real and imaginary parts.
    # Each shift grows the live parity interval by one site. No periodic indexing.
    z = np.zeros((2, 23 + 4 * blocks), complex)
    u = np.empty_like(z)
    z[0, 0] = 1
    z[1, 22] = 1j
    rates = np.zeros((blocks, 3))
    for t in range(4 * blocks):
        n = 23 + t
        k = t % 4
        idx = np.arange(1 - t % 2, 39, 2)
        sl = slice((4 + t - t % 2) // 2, (4 + t - t % 2) // 2 + len(idx))
        local = z[:, sl]
        row = w[k, idx]
        rates[t // 4] += np.array(
            [
                row @ (local.real**2).sum(0),
                row @ (local.imag**2).sum(0),
                2 * row @ (local.real * local.imag).sum(0),
            ]
        )
        # Shift and rotate first in free space then apply the field on the output parity.
        u[0, 0], u[1, 0] = -0.8 * z[1, 0], 0.6 * z[1, 0]
        u[0, n], u[1, n] = 0.6 * z[0, n - 1], 0.8 * z[0, n - 1]
        u[0, 1:n] = 0.6 * z[0, : n - 1] - 0.8 * z[1, 1:n]
        u[1, 1:n] = 0.8 * z[0, : n - 1] + 0.6 * z[1, 1:n]
        idx = np.arange(t % 2, 39, 2)
        a = angle[k, idx]
        start_index = (4 + t + t % 2) // 2
        window = u[:, start_index : start_index + len(idx)]
        x, y = window
        window[:] = np.cos(a) * x - np.sin(a) * y, np.sin(a) * x + np.cos(a) * y
        z, u = u, z
    require(
        abs((z.real**2).sum() - 1) < 1e-10
        and abs((z.imag**2).sum() - 1) < 1e-10
        and abs((z.real * z.imag).sum()) < 1e-10,
        "isometry",
    )
    partial = np.cumsum(
        rates * beta ** (-np.arange(blocks, dtype=float))[:, None], axis=0
    )
    prior = json.loads((OUT / "dark_history.json").read_text())
    err = abs(partial[11] * beta**11 - np.array([prior[k][0] for k in "ABC"])).max()
    require(err < 1e-11, "tick 96")
    tail = abs(w).max(axis=1).sum() / (1 - 1 / beta)
    eig = np.array([spectrum(q) for q in partial])
    sign = (eig[:, 0] > 0).astype(int) - (eig[:, 1] < 0).astype(int)
    changes = (np.flatnonzero(np.diff(sign)) + 2).tolist()
    rows = []
    for i in sorted(
        set(
            [
                1,
                2,
                3,
                4,
                5,
                6,
                7,
                8,
                9,
                10,
                12,
                16,
                24,
                32,
                64,
                128,
                256,
                512,
                1024,
                2048,
                4096,
                blocks,
            ]
            + changes
        )
    ):
        a, b, m = partial[i - 1]
        rows.append(
            {
                "t": 8 * i,
                "ABC": [a, b, m],
                "eigen": eig[i - 1].tolist(),
                "both": a + b + m,
                "reverse": a + b - m,
                "tail": tail * beta ** (-i),
            }
        )
    wins = np.flatnonzero(eig[:, 0] > tail * beta ** (-np.arange(1, blocks + 1)))
    require(
        len(wins) > 0 and sign[0] == -1 and changes == [4] and sign[-1] == 1,
        "discounted reversal",
    )
    # Geometric tail excludes roundoff and finite derivative approximation.
    result = {
        "first_tail_margin_tick": 8 * (int(wins[0]) + 1),
        "tail_scope": "unit input, fixed numerical weights, excludes roundoff",
        "beta": beta,
        "beta_error": abs(beta - small),
        "weight_error": abs(w - base).max(),
        "t96_error": err,
        "changes": changes,
        "rows": rows,
    }
    print(rows[-1], changes, err)
    write("dark_discount", result)
    np.savez_compressed(
        OUT / "dark_discount.npz", weights=w, rates=rates, partial=partial
    )


if __name__ == "__main__":
    run()
