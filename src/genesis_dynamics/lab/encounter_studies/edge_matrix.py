"""Occupied four-phase matching directly on internal rails, with exterior feedback."""

from fractions import Fraction as F
from math import isqrt

import numpy as np

from .edge_filter import seed_frames
from .stock_filter import require

FIELD_PIN = "de89d5760da502847bef168d6e35e331049c3ce89383dbee8c1b8aee8160870e"
FIELD_PREP = "weak B22, local registered comparison-box return, four-walk field difference cumulative squares O(sqrt N)"
FIELD_OBS = "occupied h(2n+1,j) over |j|<=20"


def certificate():
    # q=.6-.8i. The other edges follow by conjugation and harmonic permutation.
    # R(1/(q i^l)) = i, sqrt(7)/4 - 3i/4, and their negatives.
    frames = seed_frames()
    root = F(isqrt(7 << 100), 1 << 50)
    N = 328
    scale = 1 << 26
    real, imag = np.zeros((2, N, N), dtype=np.int64)

    def idx(t, j, y):
        return 82 * (t % 4) + 2 * (j + 20) + y

    for t in range(4):
        for j in range(-20, 21):
            h = frames[1 + 2 * (t % 2)][j if t < 2 else -j][1]
            c = (3 - 3 * h * h + 8 * h) / (5 * (1 + h * h))
            s = (4 - 4 * h * h - 6 * h) / (5 * (1 + h * h))
            for y, (u, v) in enumerate(((c, -s), (s, c))):
                row = idx(t + 1, j, y)
                entries = {idx(t + 1, j, y): (F(3, 5), -F(4, 5))}
                if j > -20:
                    entries[idx(t, j - 1, 0)] = (-u, 0)
                if j < 20:
                    entries[idx(t, j + 1, 1)] = (-v, 0)
                if abs(j) == 20:
                    # M=U diag(R) U*, U[t,l]=i^(tl)/2. Left return has opposite sign.
                    w = u if j < 0 else -v
                    for d in (1, -1):
                        col = idx(t - d, j, int(j < 0))
                        x0, z0 = entries.get(col, (0, 0))
                        entries[col] = (
                            x0 + w * d * F(3, 8),
                            z0 + w * (F(1, 2) + d * root / 8),
                        )
                for col, (x, z) in entries.items():
                    real[row, col] = round(scale * x)
                    imag[row, col] = round(scale * z)

    # Float proposes an inverse only. Multiply its integer approximation by
    # the sparse dyadic matrix exactly, checking overflow before products.
    unit = 1 << 16
    inv = np.linalg.inv((real + 1j * imag) / scale)
    require(np.max(abs(inv)) < 1e4, "proposal size")
    x, y = [np.rint(unit * v).astype(np.int64) for v in (inv.real, inv.imag)]
    weight = int((abs(x) + abs(y)).sum(axis=1).max())
    require(
        weight * int((abs(real) + abs(imag)).max()) + unit * scale < 2**62,
        "integer products",
    )
    resid = [0] * N
    for j in range(N):
        ix = np.flatnonzero(real[:, j] | imag[:, j])
        a, b = real[ix, j], imag[ix, j]
        re = x[:, ix] @ a - y[:, ix] @ b
        im = x[:, ix] @ b + y[:, ix] @ a
        re[j] -= unit * scale
        for i, val in enumerate((abs(re) + abs(im)).tolist()):
            resid[i] += val
    # At most five entries per row. Round either component by ≤1/2 unit.
    # Each coin coefficient varies by ≤2|δh|. Each feedback entry has modulus ≤1.
    err = 5 * (F(1, scale) + F(1, 1 << 50) + F(4, 10**9))
    bound = F(max(resid), unit * scale) + F(weight, unit) * err
    require(bound < 1, "threshold inverse")
    return bound, F(weight, unit) / (1 - bound)


if __name__ == "__main__":
    print(tuple(map(float, certificate())))
