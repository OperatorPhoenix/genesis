"""One finite shifted-frequency shell. Scalar port observations only."""

from itertools import permutations, product

import numpy as np
import sympy as sp

from .flag_correlation import SITES
from .flag_selector import BAR, EDGES, V, require, write
from .flag_square import field
from .marker_modes import I, J


def main():
    rows = []
    errors = []
    couplings = []
    e = np.ones(8) / np.sqrt(8)
    rest = (np.eye(8)[7] - np.eye(8)[6]) / np.sqrt(2)
    lam = 0.8 - 0.6j
    for c in sorted(set(permutations((3, 4, 4)))):
        for signs in product((-1, 1), repeat=3):
            s = [sign * (7 - v) for v, sign in zip(c, signs, strict=True)]
            k = np.arctan2(s, c)
            x, y = [v - sp.I * u for v, u in zip(c[:2], s[:2], strict=True)]
            phase = [25, 5 * x, x * y, 5 * y]
            rows.append([d * z for d in (5, *s) for z in phase])
            se = (np.exp(-1j * V @ k) * e)[list(BAR)]
            a = e - lam * se
            a /= np.linalg.norm(a)
            w = a[I] * rest[J] - a[J] * rest[I]
            link = EDGES[[0, 2, 1, 3]] @ w.conj()
            observed = link * np.exp(-1j * SITES @ k)
            couplings.append(abs(link[0]))
            errors.append(
                max(
                    abs(field(k) @ w + lam * w).max(),
                    abs(observed - link[0] * np.array(phase, complex) / 25).max(),
                )
            )
    m = sp.Matrix(rows)
    _, pivots = m.T.rref()
    det = sp.expand(m[list(pivots), :].det(method="domain-ge"))
    require(len(pivots) == 16 and det != 0, "complex rank")
    q = np.array(rows, complex) / 125
    stock = q[:, :4]
    # Plant a port profile, project three velocity moments off all observed columns.
    target = stock @ np.array([1, -2, 3, 1])
    moments = target[:, None] * q[:, 4::4] / (4 * 0.6)
    spectator = moments - stock @ np.linalg.lstsq(stock, moments, rcond=None)[0]
    gram = spectator.conj().T @ moments
    leak = abs(stock.conj().T @ spectator).max()
    require(
        max(errors) < 1e-13
        and min(couplings) > 0.2
        and leak < 1e-12
        and np.linalg.eigvalsh(gram).min() > 0,
        "planted shell",
    )
    data = {
        "cosine": "−4/5",
        "rows": len(rows),
        "rank": len(pivots),
        "pivots": pivots,
        "determinant": str(det),
        "sv_min": np.linalg.svd(q, compute_uv=False)[-1],
        "coupling": min(couplings),
        "error": max(errors),
        "leak": leak,
        "gram": gram.real.tolist(),
        "scope": "Finite modal plant, four projected port columns, add conjugate shell for real fields. No statement about all local rails or actual scattering amplitude.",
    }
    print(data)
    write("port_shell", data)


if __name__ == "__main__":
    main()
