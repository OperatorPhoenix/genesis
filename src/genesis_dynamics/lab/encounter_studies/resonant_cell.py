"""Finite slow windows of a reciprocal cell with two occupied cosine levels.
Differentiates the full reduced recurrence, including scalar harmonics.
"""

import numpy as np

from .audit import write
from .stock_filter import require

x, y, z = np.indices((4, 2, 2)).reshape(3, -1)
idx = np.arange(16).reshape(4, 2, 2)
P = (
    2 * np.eye(16)
    + sum(np.eye(16)[np.roll(idx, s, j).ravel()] for j in range(3) for s in (-1, 1))
) / 8
u = (-1.0) ** y
v = (-1.0) ** (x + y + z)
res = np.array([1.0, 0, -1, 0])[x] * (-1.0) ** z
det = np.array([1.0, 0, -1, 0])[x]
shift = np.roll(idx, 2, axis=0).ravel()
parity = (-1.0) ** (x + z)


def advance(Z, F):
    # First axis lists base, variations of both mean slots together and of velocity.
    w, a, b = Z
    pw, pa, pb = Z @ P / 2
    h, l, m = F @ (np.eye(16) + P)
    T = (h + w * pw) / (1 - w * w)
    X = (l + a * pw + w * pa + 2 * w * a * T) / (1 - w * w)
    Y = (m + b * pw + w * pb + 2 * w * b * T) / (1 - w * w)
    return (
        2 * (Z @ P / 2 + np.array([T * w, T * a + X * w, T * b + Y * w])),
        2 * (np.array([T, X, Y]) - F),
        T,
    )


def run(H):
    r = 1 / H
    params = [(0.0, 0.0, 0.0)] + [
        (p, g, t)
        for p in (0.25, 0.75)
        for g in (0.5, 2.0, 4.0, 6.0)
        for t in (0.0, 0.25, 0.5, 0.75)
    ]
    n = len(params)

    def state(a):
        return np.stack(
            (np.broadcast_to(a, (n, 16)), np.zeros((n, 16)), np.zeros((n, 16)))
        )

    Z = state(r * (u + v))
    old = state(r * 0.25 * (u - v))
    F = state(
        [r * g * np.cos(np.pi * t) * (res if p == 0.25 else det) for p, g, t in params]
    )
    lag = state(
        [
            r * g * np.cos(np.pi * t - np.arccos(p)) * (res if p == 0.25 else det)
            for p, g, t in params
        ]
    )
    F[1] = lag[1] = 1
    lag[2] = -r
    history = []
    peak = np.zeros(n)
    symmetry = np.zeros(n)
    for i in range(1, 4 * H + 1):
        a, b, T = advance(Z, F)
        Z, old = a - old, Z
        F, lag = b - lag, F
        peak = np.maximum(peak, np.abs([Z[0], F[0], T]).max(axis=(0, 2)))
        symmetry = np.maximum(
            symmetry,
            np.abs(
                [Z[0][:, shift] - (-1) ** i * parity * Z[0], F[0][:, shift] + F[0]]
            ).max(axis=(0, 2)),
        )
        if i % (H // 2) == 0:
            history.append(F.mean(axis=-1).T)
    # Verify analytic tangent against a symmetric finite difference on all cases.
    check = []
    for e in (-1e-7, 1e-7):
        zz = state(r * (u + v))[0]
        oo = state(r * 0.25 * (u - v))[0]
        ff = (
            state(
                [
                    r * g * np.cos(np.pi * t) * (res if p == 0.25 else det)
                    for p, g, t in params
                ]
            )[0]
            + e
        )
        ll = state(
            [
                r * g * np.cos(np.pi * t - np.arccos(p)) * (res if p == 0.25 else det)
                for p, g, t in params
            ]
        )[0] + e * (1 - r)
        for _ in range(2 * H):
            pz = zz @ P
            turn = (ff + ff @ P + zz * pz / 2) / (1 - zz**2)
            zz, oo = pz + 2 * turn * zz - oo, zz
            ff, ll = 2 * (turn - ff) - ll, ff
        check.append(ff.mean(axis=1))
    err = abs((check[1] - check[0]) / 2e-7 - history[3][:, 1:].sum(axis=1))
    require(max(err) < 0.001 and max(peak) < 0.10, "combined tangent or section range")
    return [
        {
            "H": H,
            "p": p,
            "g": g,
            "phase_pi": t,
            "peak": peak[j],
            "max_symmetry_error": symmetry[j],
            "records": np.array(history)[:, j].tolist(),
            "secant_error": err[j],
        }
        for j, (p, g, t) in enumerate(params)
    ]


def main():
    for w, p in ((u, 0.5), (v, -0.5), (res, 0.25), (det, 0.75), (res * u, -0.25)):
        require(np.array_equal(P @ w, p * w), "planted eigenmode")
    rows = []
    for H in (128, 256, 512):
        data = run(H)
        rows.extend(data)
        for p in (0, 0.25, 0.75):
            subset = [t for t in data if t["p"] == p]
            norms = [float(np.linalg.norm(t["records"][-1][1:])) for t in subset]
            print(
                H,
                p,
                min(norms),
                max(norms),
                max(t["secant_error"] for t in subset),
                max(t["peak"] for t in subset),
            )
    write(
        "resonant_cell",
        {
            "rows": rows,
            "scope": "4x2x2 reduced real section. r=1/H. Standing P=.5 and -.5 with common initial cosine phase zero. Scalar g*r cos(Kx) cos(omega n+phase), p=.25 resonant or .75 detuned for the indicated conversion. No subsequent drive. Peak covers z,F,T. Finite sensitivity, no Floquet or survival verdict.",
            "times": [0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4],
            "columns": [
                "mean F",
                "derivative constant mean addition",
                "derivative scaled velocity via lag minus r",
            ],
            "combined_check": "central +/-1e-7 along sum of tangent seeds at slow time 2",
        },
    )


if __name__ == "__main__":
    main()
