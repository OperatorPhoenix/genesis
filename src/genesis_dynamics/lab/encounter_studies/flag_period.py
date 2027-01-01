"""Period-two active port. Full modal operator and constrained static minimum."""

from fractions import Fraction
from itertools import product

import numpy as np
from scipy.linalg import block_diag, eigvals, null_space

from .flag_modes import BAR, ELL, E, V, exterior, require, wedge, write

G = list(product((0, 1), repeat=3))
N = len(G)
HOT = sum(Fraction(x[0], 4) / (1 - (1 - Fraction(sum(x), 2)) ** 2) for x in G[1:]) / N
CHI = 1 / (4 * N * HOT)
KAPPA = 1 / (1 + CHI)


def solve(direction, r):
    h = np.array(direction) / np.linalg.norm(direction)
    ops = []
    rows = []
    for shift in G:
        k = r * h + np.pi * np.array(shift)
        s = np.diag(np.exp(-1j * (V @ k)))[list(BAR)]
        ops.append(exterior(s @ (2 * np.outer(E, E) - np.eye(8))))
        rows.append(2 * wedge(E, s @ E).conj())
    z = block_diag(*ops)
    d = block_diag(*rows)
    a = np.tile(ELL, N) / np.sqrt(N)
    m = np.zeros((len(a) + 1, len(a) + 1), complex)
    m[:-1, :-1] = z - np.outer(a, a @ z)
    m[:-1, -1] = a
    m[-1, :-1] = -a @ z
    require(np.linalg.norm(m.conj().T @ m - np.eye(len(m))) < 1e-11, "unitary")
    phase = np.sort(np.angle(eigvals(m)))
    fixed = int((abs(phase) < 1e-9).sum())
    if r == 0:
        return {"fixed": fixed, "gap": min(abs(phase[abs(phase) > 1e-9]))}
    slopes = phase[(abs(phase) > 1e-9) & (abs(phase) < 0.1)] / r
    s = 0.5 * np.sqrt(h[0] ** 2 + float(KAPPA) * (1 - h[0] ** 2))
    pred = np.array([-0.5, -s, s, 0.5])
    require(len(slopes) == 4, "moving count")
    # Quotient out the local redistributable charge. Unit incident zero harmonic.
    edge = d @ a
    free = null_space(edge.conj()[None, :]).conj().T
    target = np.eye(N)[0]
    field = np.linalg.lstsq(free @ d, free @ target, rcond=None)[0]
    state = np.r_[field, 0]
    cost = r * r * np.vdot(field, field).real
    limit = 1 / (1 + float(CHI) * h[0] ** 2)
    stationarity = np.linalg.norm(m @ state - state) / np.linalg.norm(state)
    defect = np.linalg.norm(free @ (d @ field - target))
    require(max(defect, stationarity) < 1e-9, "static")
    return {
        "direction": direction,
        "r": r,
        "fixed": fixed,
        "slopes": slopes.tolist(),
        "pred": pred.tolist(),
        "err": max(abs(slopes - pred)),
        "scaled_cost": cost,
        "limit": limit,
        "cost_error": abs(cost - limit),
        "stationarity": stationarity,
        "defect": defect,
    }


def main():
    dc = solve((1, 0, 0), 0)
    print(HOT, CHI, KAPPA, dc)
    rows = [
        solve(h, r)
        for h in ((1, 0, 0), (0, 1, 0), (1, 2, 3))
        for r in (0.1, 0.01, 0.001, 0.0001)
    ]
    for a in rows[3::4]:
        print(a)
    require(
        max(max(t["err"], t["cost_error"]) for t in rows[3::4]) < 1e-7, "small momentum"
    )
    write(
        "flag_period",
        {
            "dc": dc,
            "hot": str(HOT),
            "chi": str(CHI),
            "kappa": str(KAPPA),
            "rows": rows,
            "scope": "Modal only. Period two per dimension. 224 field components plus one active port. Seven independent passive sign flips omitted. Physical momentum per site and phases per section. Static target unit zero harmonic modulo the local edge.",
        },
    )


if __name__ == "__main__":
    main()
