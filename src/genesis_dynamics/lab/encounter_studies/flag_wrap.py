"""Two parallel wrapping lines in an L=2 cell. Full Bloch and quotient probes."""

import numpy as np
from scipy.linalg import block_diag, null_space, schur

from .flag_period import BAR, ELL, E, G, N, V, exterior, require, wedge, write
from .marker_modes import electric


def solve(lines, direction, r):
    h = np.array(direction) / np.linalg.norm(direction)
    ops = []
    rows = []
    sites = [(x, y, z) for y, z in lines for x in (0, 1)]
    a = np.kron((-1.0) ** (np.array(G) @ np.array(sites).T), ELL[:, None]) / np.sqrt(N)
    for shift in G:
        k = r * h + np.pi * np.array(shift)
        s = np.diag(np.exp(-1j * (V @ k)))[list(BAR)]
        ops.append(exterior(s @ (2 * np.outer(E, E) - np.eye(8))))
        rows.append(2 * wedge(E, s @ E).conj())
    z = block_diag(*ops)
    d = block_diag(*rows)
    m = np.block([[z - a @ (a.T @ z), a], [-a.T @ z, np.zeros((len(sites),) * 2)]])
    require(np.linalg.norm(m.conj().T @ m - np.eye(len(m))) < 1e-11, "unitary")
    tri, basis = schur(m, output="complex")
    phase = np.angle(tri.diagonal())
    fixed = abs(phase) < 1e-10
    slow = abs(phase) < 0.05
    weight = abs(electric @ basis[:28]) ** 2
    row = {
        "lines": lines,
        "direction": direction,
        "r": r,
        "fixed": int(fixed.sum()),
        "slow": int(slow.sum()),
        "slow_E": weight[:, slow].sum(1).tolist(),
        "port_fixed": float(np.linalg.norm(basis[len(z) :, fixed]) ** 2),
    }
    if not r:
        f = null_space(np.eye(len(z)) - z, rcond=1e-10)
        gram = (a.T @ f) @ (a.T @ f).conj().T
        row["gram"] = np.linalg.eigvalsh(gram).tolist()
        row["uniform_leak"] = float(
            np.linalg.norm((np.eye(28) - ops[0]) @ basis[:28, fixed])
        )
        return row
    slopes = phase[slow] / r
    expected = np.array([-0.5, -abs(h[0]) / 2, abs(h[0]) / 2, 0.5])
    row["moving"] = np.sort(slopes[abs(slopes) > 1e-6]).tolist()
    row["visible_error"] = float(max(min(abs(slopes - s)) for s in expected))
    extra = abs(h[0]) * (1 / 3 if lines[1] == (1, 1) else np.sqrt(7 / 72))
    if extra:
        near = np.argsort(abs(abs(slopes) - extra))[:2]
        row["extra_error"] = float(max(abs(abs(slopes[near]) - extra)))
        row["extra_E"] = float(weight[:, slow][:, near].sum())
    free = null_space((d @ a).conj().T, rcond=1e-11).conj().T
    target = np.eye(N)[0]
    field = np.linalg.lstsq(free @ d, free @ target, rcond=None)[0]
    state = np.r_[field, np.zeros(len(sites))]
    row["scaled_cost"] = float(r * r * np.linalg.norm(field) ** 2)
    row["static_error"] = float(np.linalg.norm(m @ state - state))
    row["relative_static_error"] = row["static_error"] / float(np.linalg.norm(state))
    row["defect"] = float(np.linalg.norm(free @ (d @ field - target)))
    return row


def main():
    rows = []
    for lines in (((0, 0), (1, 1)), ((0, 0), (1, 0))):
        dc = solve(lines, (1, 0, 0), 0)
        print(dc)
        rows.append(dc)
        for h in ((1, 0, 0), (0, 1, 0), (1, 2, 3), (1, 100, 0)):
            for r in (0.01, 0.001, 0.0001):
                row = solve(lines, h, r)
                rows.append(row)
            print(row["extra_E"] if h[0] else row["relative_static_error"])
            require(
                row["visible_error"] < 1e-8
                and row["relative_static_error"] < 1e-9
                and abs(row["scaled_cost"] - int(h[0] == 0)) < 1e-8,
                "limits",
            )
            if h[0]:
                require(
                    row["extra_error"] < 1e-8 and row["extra_E"] < 1e-7, "hidden pair"
                )
    write(
        "flag_wrap",
        {
            "rows": rows,
            "scope": "Two complete parallel lines per 2-cube, passive flips omitted. Modal data per four-tick section, physical k.",
        },
    )


if __name__ == "__main__":
    main()
