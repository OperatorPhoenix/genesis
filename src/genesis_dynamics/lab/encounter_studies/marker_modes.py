"""Small momentum controls for the analytic steady response. No native evolution."""

import numpy as np

from .allways import BAR
from .allways_wedge import wedge
from .mobile_marker import E, I, J, L, V, require, write

B = (np.eye(8)[:6:2] - np.eye(8)[1:6:2]) / np.sqrt(2)
electric = wedge(E, B)
magnetic = wedge(np.roll(B, -1, axis=0), np.roll(B, -2, axis=0))


def modal(k, p):
    phase = np.exp(-1j * (V @ k))
    u = (phase[:, None] * (2 * np.outer(E, E) - np.eye(8)))[list(BAR)]
    z = u[I[:, None], I] * u[J[:, None], J] - u[J[:, None], I] * u[I[:, None], J]
    a = np.exp(-1j * k[0])
    m = a * np.eye(28) - np.linalg.matrix_power((np.eye(28) + z) / 2, p)
    w = wedge(E, (phase * E)[list(BAR)])
    if k[0] == 0:
        # The flat eigenspace is undetermined. Set only its minimum q=1 part.
        field = np.linalg.lstsq(m, L, rcond=1e-10)[0] + w / (2 * np.vdot(w, w))
    else:
        field = np.linalg.solve(m, L)
    return (
        field,
        float(abs(2 * np.vdot(w, field) - 1)),
        float(np.linalg.norm(m @ field - L)),
    )


def row(direction, p, r):
    h = np.array(direction) / np.linalg.norm(direction)
    k = r * h
    w, charge, residual = modal(k, p)
    v = np.array([1 / p, 0, 0])
    c = 0.25
    e = 1j * (h - (v @ h) * v / c**2) / (1 - (v @ h) ** 2 / c**2)
    b = -np.cross(v, e) / c
    pred = e @ electric + b @ magnetic
    dipole = np.expm1(-2j * k[0]) * w
    return {
        "p": p,
        "h": h.tolist(),
        "r": r,
        "charge": charge,
        "residual": residual,
        "e": (r * electric @ w).imag.tolist(),
        "b": (r * magnetic @ w).imag.tolist(),
        "err": float(np.linalg.norm(r * w - pred)),
        "dipole_err": float(np.linalg.norm(dipole + 2j * h[0] * pred)),
    }


def main():
    tests = []
    for p in (5, 6, 12):
        for h in ((1, 0, 0), (0, 1, 0), (1, 2, -3), (-2, 1, 1)):
            for r in (0.01, 0.001, 0.0001):
                tests.append(row(h, p, r))
    cone = []
    for p in (1, 2, 3, 4):
        for r in (0.01, 0.003, 0.001, 0.0003):
            for j in (0, 1):
                angle = np.arccos(p / 4) + j * (np.sqrt(r) if p == 4 else r)
                k = r * np.array([np.cos(angle), np.sin(angle), 0])
                z, q, res = modal(k, p)
                norm = float(np.linalg.norm(z))
                cone.append(
                    {
                        "p": p,
                        "r": r,
                        "offset": j,
                        "charge": q,
                        "residual": res,
                        "norm": norm,
                        "scaled": norm
                        * r ** (1 if p == 4 and j == 0 else 1.5 if p == 4 else 2),
                        "dipole": norm * abs(np.expm1(-2j * k[0])),
                    }
                )
    for t in tests[2::3]:
        print(t["p"], t["h"], t["err"], t["dipole_err"], t["e"], t["b"])
    for t in cone[6::8]:
        print(t["p"], t["scaled"])
    print(
        max(t["charge"] for t in tests + cone), max(t["residual"] for t in tests + cone)
    )
    require(max(t["err"] for t in tests[2::3]) < 0.01, "sign and scale")
    write(
        "marker_modes",
        {
            "tests": tests,
            "cone": cone,
            "scope": "Modal linear solves only. The kx=0 extension fixes minimum charge and no other flat component. Dipole spacing two along x.",
        },
    )


if __name__ == "__main__":
    main()
