"""Local free-frequency read after compact launches in the invariant cell."""

import numpy as np

from .audit import write
from .resonant_cell import P, parity, shift, x, y, z
from .stock_filter import require


def run(H, matter, field, phase):
    # Two occupied y lines at x=0,2 z=0. Read a blank at (0,0,1).
    recv = np.flatnonzero((x == 0) & (y == 0) & (z == 1)).item()
    pulse = np.array([1.0, 0, -1, 0])[x] * (z == 0)
    r = 1 / H
    a = r * matter * (-1.0) ** y * abs(pulse)
    b = 0 * a
    f = r * field * np.cos(phase) * pulse
    l = r * field * np.sin(phase) * pulse
    require(all(v[recv] == 0 for v in (a, b, f, l)), "blank receiver")
    records = []
    error = 0.0
    for n in range(34):
        error = max(
            error,
            np.max(abs(f[shift] + f)),
            np.max(abs(a[shift] - (-1) ** n * parity * a)),
        )
        records.append([a[recv] / r, f[recv] / r])
        pa = P @ a
        t = (f + P @ f + a * pa / 2) / (1 - a * a)
        a, b = pa + 2 * t * a - b, a
        f, l = 2 * (t - f) - l, f
    trace = np.array(records)[:, 1]
    # Null the .75 mode, then estimate from a two-lag identity.
    band = (trace[2:] + trace[:-2]) / 2 - 0.75 * trace[1:-1]
    power = band[1:-1] @ band[1:-1]
    p = None if power < 1e-20 else band[1:-1] @ (band[:-2] + band[2:]) / (2 * power)
    # Independently identify both cosines without supplying either frequency.
    m = (trace[2:] + trace[:-2]) / 2
    M = np.column_stack((m[1:-1], -trace[2:-2]))
    coef, _, rank, sv = np.linalg.lstsq(M, (m[2:] + m[:-2]) / 2, rcond=None)
    roots = None
    if rank == 2:
        disc = coef[0] ** 2 - 4 * coef[1]
        require(disc > 0, "real distinct cosine pair")
        roots = [(coef[0] + s * np.sqrt(disc)) / 2 for s in (-1, 1)]
        require(
            max(abs(roots[0] - 0.25), abs(roots[1] - 0.75)) < 0.001,
            "two recovered frequencies",
        )
    require((rank == 2) == bool(field), "blind fit rank")
    return {
        "blind_cosines": roots,
        "singular_values": sv.tolist(),
        "H": H,
        "matter": matter,
        "field": field,
        "phase": phase,
        "records": records,
        "filtered_power": power,
        "p": p,
        "omega": None if p is None else np.arccos(p),
        "symmetry_error": error,
    }


def main():
    rows = [
        run(H, m, f, t)
        for H in (128, 256, 512, 1024)
        for m, f in ((1, 1), (0, 1), (1, 0), (0, 0))
        for t in (0.0, 0.7, 1.57)
    ]
    for H in (128, 256, 512, 1024):
        print(
            H,
            [
                (q["phase"], q["p"])
                for q in rows
                if q["H"] == H and q["matter"] and q["field"]
            ],
        )
    require(
        all(
            (
                q["p"] is None
                if not q["field"]
                else abs(q["p"] - 0.25) < (0.005 if q["matter"] else 1e-12)
            )
            for q in rows
        ),
        "planted frequency or null",
    )
    write(
        "resonant_read",
        {
            "rows": rows,
            "scope": "Two y lines in reduced 4x2x2 cell, receiver one bond away. z0=r*matter*(-1)^y*|pulse|, lag zero; F0 and lag r*field*pulse times cos and sin of phase. pulse=cos(pi*x/2) on z=0 only. Read current carrier and scalar divided by r at (0,0,1). Known .75 scalar cosine removed before local lag fit. Independent two-cosine fit uses no supplied frequencies. Finite read, no autonomous filter, phase locking or propagation range claim.",
        },
    )


if __name__ == "__main__":
    main()
