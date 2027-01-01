"""All flags active. One four-tick section per Bloch update."""

import numpy as np
from scipy.linalg import schur

from .flag_exchange import BAR, ELL, V, require, write
from .marker_modes import E, electric, wedge
from .shifted_filter import exterior


def check(direction, r):
    h = np.array(direction) / np.linalg.norm(direction)
    k = r * h
    s = np.diag(np.exp(-1j * (V @ k)))[list(BAR)]
    z = exterior(s @ (2 * np.outer(E, E) - np.eye(8)))
    a = ELL @ z
    m = np.zeros((29, 29), complex)
    m[:28, :28] = z - np.outer(ELL, a)
    m[:28, 28] = ELL
    m[28, :28] = -a
    tri, basis = schur(m, output="complex")
    val = tri.diagonal()
    theta = np.angle(val)
    slow = abs(theta) < 0.3
    fixed = abs(theta) < 1e-10
    weights = abs(electric @ basis[:28]) ** 2
    q = 2 * wedge(E, s @ E).conj()
    qweight = abs(q @ basis[:28]) ** 2
    require(
        np.linalg.norm(m.conj().T @ m - np.eye(29)) < 1e-12 and slow.sum() == 11,
        "unitary cluster",
    )
    require(
        np.linalg.norm(
            q @ m[:28] - np.r_[q, 0] - (np.exp(-1j * k[0]) - 1) / 2 * np.r_[-a, 1]
        )
        < 1e-12,
        "continuity",
    )
    signs = sorted([-0.5, 0.5, -abs(h[0]) / 2, abs(h[0]) / 2] + [0] * 7)
    slopes = np.sort(theta[slow]) / r if r else np.zeros(11)
    return {
        "direction": direction,
        "r": r,
        "phases": sorted(theta.tolist()),
        "fixed": int(fixed.sum()),
        "minus": int((abs(val + 1) < 1e-10).sum()),
        "slopes": slopes.tolist(),
        "err": float(max(abs(slopes - signs))) if r else None,
        "outer_gap": float(min(abs(theta[~slow]))),
        "slow_weight": weights[:, slow].sum(1).tolist(),
        "fixed_weight": weights[:, fixed].sum(1).tolist(),
        "ex_weights_phase_order": weights[0, np.argsort(theta)].tolist(),
        "ex_pair": weights[0, (abs(theta) > 0.3) & (abs(theta) < 1)].sum(),
        "ex_pi": weights[0, abs(theta) > 3].sum(),
        "p_slow": float((abs(basis[28, slow]) ** 2).sum()),
        "q_slow": float(qweight[slow].sum()),
        "q_fixed": float(qweight[fixed].sum()),
        "q_total": float(qweight.sum()),
    }


def main():
    dc = check((1, 0, 0), 0)
    require(
        dc["fixed"] == 11
        and dc["minus"] == 16
        and abs(dc["outer_gap"] - np.arccos(0.75)) < 1e-12
        and dc["slow_weight"][0] < 1e-20,
        "dc",
    )
    print(dc)
    rows = [
        check(h, r)
        for h in [(1, 0, 0), (0, 1, 0), (1, 2, 3)]
        for r in [0.1, 0.01, 0.001, 0.0001]
    ]
    for row in rows:
        require(
            row["err"] < 0.03 * row["r"] ** 2
            and row["fixed"] == (9 if row["direction"][0] == 0 else 7),
            "direction",
        )
        print(
            row["direction"],
            row["r"],
            row["fixed"],
            row["err"],
            row["slow_weight"][0],
            row["outer_gap"],
            np.round(row["slopes"], 6),
        )
    write(
        "flag_modes",
        {
            "dc": dc,
            "rows": rows,
            "scope": "All active, one section per four ticks, phases in radians per section, effective 29 by 29 symbol. Slow means absolute phase below .3, fixed within 1e-10. Orthogonal Schur weights. q row squared weights unnormalized.",
        },
    )


if __name__ == "__main__":
    main()
