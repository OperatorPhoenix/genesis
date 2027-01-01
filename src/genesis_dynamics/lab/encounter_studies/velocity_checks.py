"""Reduced scattering controls. No realization by a nonlinear medium assumed."""

import numpy as np

from .jet_rank import grams
from .plane import OUT, require, write
from .velocity_bound import apply, exclusion, measure


def reflect(a, m):
    n = 4 * m
    q = np.zeros((n, 2))
    # Two quiet sites on either side absorb the finite filter radius.
    j = np.arange(1, m - 3)
    q[2 : m - 2, 0] = np.sin(np.pi * j / (m - 3)) ** 4 * np.array([1, 0, -1, 0])[j % 4]
    v = apply(q, a, "filter")
    require(not v[m:].any(), "support")
    v /= np.linalg.norm(v)
    w = apply(v, a)
    mu = float(np.sum(v * w))
    std = float(np.linalg.norm(w - mu * v))
    # In span(v, residual), reflection flips just the two off-diagonal
    # entries of V. Both singular values of the defect equal 2*std.
    if m <= 32:
        U = np.eye(2 * n) - 2 * np.outer(v, v)
        dense = measure(U, a, m)
        for key, k in (("operator", 1), ("HS", np.sqrt(2))):
            require(abs(dense[key]["defect"] - 2 * k * std) < 1e-12, "rank two")
    lower = exclusion(a, n, m, 2.0, 0.0, lossless=True, common_time=True)["floor"]
    require(2 * std >= lower, "reflection")
    return {
        "width": m,
        "velocity": mu,
        "defect": 2 * std,
        "scaled": m * m * 2 * std,
        "floor": lower,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(821)
    n = 17
    I = np.eye(2 * n)
    _, H, P = grams(n)
    require(
        np.max(
            abs(
                apply(I.reshape(-1, n, 2), 0.6).reshape(I.shape).T
                - np.linalg.solve(H, P)
            )
        )
        < 1e-13,
        "independent Grams",
    )
    logs = []

    def test(a, U, m, label):
        result = measure(U, a, m)
        for row in result.values():
            if label in ("flat", "wrap", "loss"):
                require(row["status"] == "missing", "scope")
            elif label in ("identity", "outside"):
                require(row["status"] == "unresolved", "null")
            else:
                require(
                    row["status"] == "exclude" and row["defect"] >= row["floor"],
                    "bound",
                )
        logs.append(dict(a=a, label=label, width=m, **result))

    for a in (0.6, 0.8):
        for m in (1, 2, 3, 4, 5):
            U = I.copy()
            U[: 2 * m, : 2 * m] = np.linalg.qr(rng.normal(size=(2 * m, 2 * m)))[0]
            test(a, U, m, "distributed")
            Z = I.astype(complex)
            z = rng.normal(size=(2 * m, 2 * m, 2))
            Z[: 2 * m, : 2 * m] = np.linalg.qr(z[..., 0] + 1j * z[..., 1])[0]
            test(a, Z, m, "complex")
        for angle in (0.001, 0.41, 2.4):
            U = I.copy()
            c, s = np.cos(angle), np.sin(angle)
            U[:2, :2] = [[c, -s], [s, c]]
            test(a, U, 1, "point")
            U[-2:, -2:] = [
                [np.cos(angle / 20), -np.sin(angle / 20)],
                [np.sin(angle / 20), np.cos(angle / 20)],
            ]
            test(a, U, 1, "tail")
        test(a, I, 1, "identity")
        test(a, np.roll(I, 2, axis=0), 1, "outside")
        test(a, 0.9 * I, 1, "loss")
        test(a, np.diag([-1.0, 1.0, 1.0, 1.0]), 1, "wrap")
    test(0.0, np.diag([-1.0] + [1.0] * (2 * n - 1)), 1, "flat")
    scales = []
    for a in (0.6, 0.8):
        rows = [reflect(a, m) for m in (16, 32, 64, 128, 256, 512, 1024, 2048, 4096)]
        print(a, [(q["width"], q["scaled"]) for q in rows])
        scales.append({"a": a, "rows": rows})
    for key in ("operator", "HS"):
        valid = [q[key] for q in logs if q[key]["status"] == "exclude"]
        print(key, len(valid), min(v["defect"] / v["floor"] for v in valid))
    write("velocity_checks", {"logs": logs, "scales": scales})


if __name__ == "__main__":
    run()
