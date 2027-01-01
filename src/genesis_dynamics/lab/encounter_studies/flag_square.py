"""Oriented plaquette on a two-cube. Signed derivative and full Bloch check."""

from fractions import Fraction

import numpy as np
from scipy.linalg import block_diag, eigvals, null_space

from .flag_period import BAR, E, G, N, V, exterior, require, wedge, write
from .marker_modes import I, J, electric


def field(k):
    u = (np.exp(-1j * V @ k)[:, None] * (2 * np.outer(E, E) - np.eye(8)))[list(BAR)]
    return exterior(u)


def full(z, a):
    return np.block([[z - a @ (a.T @ z), a], [-a.T @ z, np.zeros((4, 4))]])


def rat(v):
    return str(Fraction(float(v)).limit_denominator(100000))


def solve(reverse):
    sites = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]])[
        :: (-1 if reverse else 1)
    ]
    ds = np.roll(sites, -1, axis=0) - sites
    ell = np.array(
        [
            wedge(
                E,
                (np.eye(8)[list(map(tuple, V)).index(tuple(d))] - np.eye(8)[6])
                / np.sqrt(2),
            )
            for d in ds
        ]
    )
    a = np.vstack([ell.T * ((-1.0) ** (sites @ q)) for q in G]) / np.sqrt(N)
    z = block_diag(*(field(np.pi * np.array(q)).real for q in G))
    m = full(z, a)
    on = null_space(np.eye(len(m)) - m, rcond=1e-10)
    f = null_space(np.eye(len(z)) - z, rcond=1e-10)
    w = np.linalg.lstsq(np.eye(len(z)) - z, a @ np.ones(4), rcond=1e-10)[0]
    current = np.r_[w, np.ones(4) / 2]
    residual = np.linalg.norm(m @ current - current)
    e0 = np.zeros((len(z), 3))
    e0[:28] = electric.T
    hot = f @ f.T @ a
    hot[:28] = 0
    trial = e0 - hot @ np.linalg.pinv(a.T @ hot, rcond=1e-10) @ (a.T @ e0)
    err = np.linalg.norm(a.T @ trial)
    print(
        "V",
        V,
        "err",
        err,
        residual,
        "norm",
        rat(current @ current),
        "metric",
        trial.T @ trial,
        "rank",
        on.shape,
    )
    rows = []
    area = np.cross(sites, ds).sum(0) / 2 / np.sqrt(N)
    for direction in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 2, 3)):
        n = np.array(direction) / np.linalg.norm(direction)
        deriv = np.tile((V[I] + V[J]) @ n, N)[:, None] * z
        c = trial.T @ deriv @ w
        pred = np.cross(n, area) / 2
        op = (z @ on[: len(z)]).T @ deriv @ on[: len(z)]
        vel = np.linalg.eigvalsh(op)
        pos = vel[vel > 1e-8]
        r = 1e-4
        phase = np.angle(
            eigvals(
                full(block_diag(*(field(r * n + np.pi * np.array(q)) for q in G)), a)
            )
        )
        measured = np.sort(phase[(phase > 1e-9) & (phase < 0.01)]) / r
        print(direction, c, pred, [rat(v * v) for v in pos], measured)
        predicted = np.sqrt(
            [7 / 40 * (1 + 6 / 121 * (1 - n[2] ** 2)), (1 - 0.3 * n[2] ** 2) / 4]
        )
        require(
            residual < 1e-12
            and err < 1e-12
            and np.linalg.norm(c - pred) < 1e-12
            and abs(current @ current - 121 / 48) < 1e-12,
            "current",
        )
        require(
            len(pos) == len(measured) == 2
            and np.linalg.norm(np.sort(predicted) - pos) < 1e-12
            and np.linalg.norm(measured - pos) < 1e-8,
            "branches",
        )
        rows.append(
            {
                "direction": direction,
                "coupling_over_i": c.tolist(),
                "expected": pred.tolist(),
                "speeds": pos.tolist(),
                "squares": [rat(v * v) for v in pos],
                "measured": measured.tolist(),
            }
        )
    return {
        "sites": sites.tolist(),
        "dc": on.shape[1],
        "fixed_error": residual,
        "screen_error": err,
        "norm_squared": rat(current @ current),
        "metric": (trial.T @ trial).tolist(),
        "rows": rows,
    }


def infinite(order):
    # Integrate kz first. b*b = 2 + R, b*Sb = cos x + cos y + R.
    node, weight = np.polynomial.legendre.leggauss(order)
    x = np.cos((node + 1) * np.pi / 2)
    a = x[:, None] + x
    rest = 2 * (1 + x[:, None]) * (1 + x)
    kernel = np.sqrt((2 - a) / (4 - a)) + (2 + a + 2 * rest) / np.sqrt(
        (4 + a) * (6 + a)
    )
    value = 1 + weight @ kernel @ weight / 4
    return {"order": order, "T": value, "dilute": 2 / (6**4 * value)}


def main():
    controls = [solve(False), solve(True)]
    volume = [infinite(order) for order in (12, 24, 48, 96, 192)]
    print(volume)
    require(abs(volume[-1]["T"] - volume[-2]["T"]) < 1e-9, "quadrature")
    write(
        "flag_square",
        {
            "controls": controls,
            "infinite": volume,
            "scope": "Linear folded L2 swap only. Unit current per edge, unit vector in zero harmonic. Speeds from compressed derivative. Fractions numerical reconstructions only.",
        },
    )


if __name__ == "__main__":
    main()
