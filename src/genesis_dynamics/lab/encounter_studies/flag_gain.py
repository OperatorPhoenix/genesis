"""Finite-period stationary current and tangent spectrum on the port cyclic space."""

from itertools import product

import numpy as np
from scipy.linalg import eigvals, schur

from .flag_square import field, require, write
from .triggerport import EDGES, TAU, U


def reduction(size):
    sites = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]])
    base = EDGES[[0, 2, 1, 3]].T
    groups = {}
    checks = []
    for idx in product(range(size), repeat=3):
        k = np.array(idx) * 2 * np.pi / size
        z = field(k)
        a = base * np.exp(-1j * sites @ k) / size**1.5
        u = a.sum(1)
        w = np.linalg.lstsq(np.eye(28) - z, u, rcond=1e-11)[0]
        checks.append(
            (
                np.linalg.norm(w - z @ w - u),
                a.conj().T @ w,
                np.linalg.norm(w) ** 2,
                a.conj().T @ (z @ w),
            )
        )
        tri, q = schur(z, output="complex")
        for value, row in zip(tri.diagonal(), q.conj().T @ a, strict=True):
            key = complex(round(value.real, 10), round(value.imag, 10))
            if key not in groups:
                groups[key] = [[], []]
            groups[key][0].append(value)
            groups[key][1].append(row)
    phases = []
    aa = []
    for vals, rows in groups.values():
        value = np.mean(vals)
        require(max(abs(vals - value)) < 1e-12, "separated phases")
        _, s, v = np.linalg.svd(np.array(rows), full_matrices=False)
        for t, row in zip(s, v, strict=True):
            if t > 1e-11:
                aa.append(t * row)
                phases.append(value / abs(value))
    a = np.array(aa)
    projection = sum(t[1] for t in checks)
    incoming = sum(t[3] for t in checks)
    require(
        max(
            np.linalg.norm(a.conj().T @ a - np.eye(4)),
            max(t[0] for t in checks),
            np.linalg.norm(projection - 0.5),
            np.linalg.norm(incoming + 0.5),
        )
        < 1e-12,
        "minimum current",
    )
    return (
        np.array(phases),
        a,
        {
            "size": size,
            "full": size**3 * 28 + 4,
            "reduced": len(phases) + 4,
            "dc_error": checks[0][0],
            "dc_contribution": checks[0][1].real.tolist(),
            "outgoing": projection.real.tolist(),
            "incoming": incoming.real.tolist(),
            "field_norm_sq_unit": sum(t[2] for t in checks),
            "max_residual": max(t[0] for t in checks),
        },
    )


def local(x, p):
    h = max(0.0, 16 * x * x / (16 / 11 + 32 * U * U) - TAU)
    y = 4 * h / (8 + 16 * h)
    c = (1 - y * y) / (1 + y * y)
    s = 2 * y / (1 + y * y)
    return np.array([s * x + c * p, -c * x + s * p]), h, c, s


def spectrum(j, phase, a, norm2):
    x = -j / 2
    _, h, c, s = local(x, 0.0)
    p = -c * x / (1 - s)
    target = local(x, p)[0]
    theta_prime = (
        32 * x / (16 / 11 + 32 * U * U) / ((1 + 2 * h) ** 2 + h * h / 4)
        if h > 0
        else 0.0
    )
    jac = np.array([[s - p * theta_prime, c], [-c - x * theta_prime, s]])
    eps = 1e-8
    numerical = np.column_stack(
        [
            (local(x + i, p + l)[0] - local(x - i, p - l)[0]) / (2 * eps)
            for i, l in eps * np.eye(2)
        ]
    )
    err = np.linalg.norm(jac - numerical)
    az = a.conj().T * phase
    op = np.block(
        [
            [np.diag(phase) + (jac[0, 0] - 1) * a @ az, c * a],
            [jac[1, 0] * az, s * np.eye(4)],
        ]
    )
    values = eigvals(op)
    rank = np.argsort(-abs(values))
    top = values[rank[:8]]
    det = (1 - p * theta_prime) ** 4
    gain = max(abs(values))
    require(
        err < 1e-10
        and abs(np.prod(abs(values)) - det) < 1e-11
        and np.linalg.norm(target - [-x, p]) < 1e-16,
        "tangent and determinant",
    )
    require(gain > 1 + 1e-8 if h else abs(gain - 1) < 1e-12, "gain control")
    return {
        "j": j,
        "p": p,
        "h": h,
        "theta_prime": theta_prime,
        "jac": jac.tolist(),
        "finite_difference_error": err,
        "norm": np.sqrt(norm2 * j * j + 4 * p * p),
        "det": det,
        "geometric_bound": det ** (1 / len(values)),
        "radius": gain,
        "expanding": int((abs(values) > 1 + 1e-10).sum()),
        "top": [[v.real, v.imag, abs(v)] for v in top],
    }


def main():
    phase, a, doc = reduction(5)
    doc["rows"] = [
        spectrum(j, phase, a, doc["field_norm_sq_unit"]) for j in (0.001, 0.0005)
    ]
    print(doc)
    write(
        "flag_gain",
        dict(
            **doc,
            scope="One four-edge xy square, five-cube periodic, 10 ticks per section. Omit inactive flips and free unitary orthogonal complement. Numerical reduced tangent, not infinite spectrum or raw nonlinear test.",
        ),
    )


if __name__ == "__main__":
    main()
