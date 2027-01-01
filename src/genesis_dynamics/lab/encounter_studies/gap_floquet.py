"""A1 to A9 linear response, with cyclic padding. No infinite spectral claim."""

import numpy as np
from scipy.linalg import eig

from .gap_mode import require, source, write


def spectrum(n, parity, quiet=False):
    j = np.arange(n) - n // 2
    sites = np.flatnonzero(j % 2 == parity)
    h = np.zeros((8, n))
    if not quiet:
        h[:, n // 2 - 64 : n // 2 + 64] = source()[:, :, 1]
    z = np.zeros((n, 2, n))
    z[sites] = np.eye(n).reshape(-1, 2, n)
    for t in (2, 4, 6, 8):
        l, r = np.roll(z[:, 0], 1, axis=0), np.roll(z[:, 1], -1, axis=0)
        theta = np.arctan2(4, 3) - 2 * np.arctan(h[t % 8, :, None])
        a, b = np.cos(theta), np.sin(theta)
        z = np.stack([a * l - b * r, b * l + a * r], axis=1)
    mat = z[sites].reshape(n, n)
    require(np.max(abs(mat.T @ mat - np.eye(n))) < 1e-14, "isometry")
    lam, v = eig(mat)
    return sites, mat, lam, v


def block(n, parity, quiet=False):
    sites, mat, lam, v = spectrum(n, parity, quiet)
    angle = np.angle(lam)
    edge = 4 * np.arcsin(0.6)
    p = (abs(v.reshape(-1, 2, n)) ** 2).sum(1)
    order = np.argsort(-angle)
    modes = []
    for k in order:
        if angle[k] <= edge + 1e-10:
            break
        require(abs(np.conj(lam[k]) - lam).min() < 1e-12, "conjugate")
        mass = [
            float(p[abs(sites - n // 2) <= radius, k].sum())
            for radius in (4, 8, 16, 24, 48)
        ]
        modes.append(
            {
                "angle": float(angle[k]),
                "distance_pi": float(np.pi - angle[k]),
                "mass": mass,
                "residual": float(abs(mat @ v[:, k] - lam[k] * v[:, k]).max()),
            }
        )
    require(not quiet or not modes, "vacuum")
    print(
        n,
        parity,
        quiet,
        angle.max(),
        [(r["angle"], r["mass"][1]) for r in modes],
        flush=True,
    )
    return {
        "n": n,
        "parity": parity,
        "quiet": quiet,
        "modes": modes,
        "nearest": float(np.pi - abs(angle).max()),
    }


def run():
    rows = [block(128, 0, True)] + [
        block(n, k) for n in (128, 256, 512) for k in (0, 1)
    ]
    write("gap_floquet", {"edge": float(4 * np.arcsin(0.6)), "rows": rows})


if __name__ == "__main__":
    run()
