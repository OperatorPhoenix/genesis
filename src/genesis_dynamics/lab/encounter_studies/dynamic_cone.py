"""Linear shift then coin with prescribed smooth space-time dependence."""

import json
from math import asin, pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp

from .sign_gate import OUT


def field(kind, m, t, x):
    h = np.tanh(t)
    if kind == "static":
        return 0.5 * m, 0.0, 0.0
    if kind == "time":
        return m * (0.5 + 0.15 * h), 0.0, 0.15 * m * (1 - h * h)
    y = np.tanh(x)
    if kind == "mixed":
        return (
            m * (0.5 + 0.15 * h * y),
            0.15 * m * h * (1 - y * y),
            0.15 * m * (1 - h * h) * y,
        )
    f = 0.7 + 0.05 * h
    g = 1 + 0.1 * y
    den = 1 + m * f
    b = np.sqrt((1 - f / g) / den)
    return (
        b,
        0.1 * (1 - y * y) * f / (2 * g * g * b * den),
        -0.05 * (1 - h * h) * (1 / g + m) / (2 * b * den**2),
    )


def speed(b, q):
    a = np.sqrt(1 - b * b)
    return a * np.sin(q) / np.hypot(b, a * np.sin(q))


def compute(kind, m, start):
    x0 = 0.25
    b0 = field(kind, m, 0, x0)[0]
    q0 = (
        np.sign(start) * pi / 2
        if abs(start) == 1
        else asin(start * b0 / sqrt((1 - start**2) * (1 - b0 * b0)))
    )
    v0 = speed(b0, q0)

    def flow(t, z):
        x, q = z
        b, bx, _ = field(kind, m, t, x)
        a = np.sqrt(1 - b * b)
        return speed(b, q), -b * bx * np.cos(q) / (a * np.hypot(b, a * np.sin(q)))

    def metric(t, z):
        x, v = z
        b, bx, bt = field(kind, m, t, x)
        u2 = 1 - b * b
        # Christoffels for diagonal A², −A²/u² with A proportional to b/u.
        lx = bx / (b * u2)
        lt = bt / (b * u2)
        ux = -b * bx / u2
        ut = -b * bt / u2
        return v, -u2 * lx + (lx + ux) * v * v + (2 * ut - lt) * v + (
            lt - ut
        ) * v**3 / u2

    times = np.arange(7) / 4

    def integrate(fun, second):
        result = solve_ivp(
            fun,
            [0, 1.5],
            [x0, second],
            t_eval=times,
            method="DOP853",
            rtol=2e-12,
            atol=1e-14,
        )
        if not result.success:
            raise ArithmeticError(result.message)
        return result.y.T

    ray = integrate(flow, q0)
    path = integrate(metric, v0)
    velocities = np.array(
        [
            speed(field(kind, m, t, x)[0], q)
            for t, (x, q) in zip(times, ray, strict=True)
        ]
    )
    reference = np.column_stack((ray[:, 0], velocities))
    row = {
        "profile": kind,
        "parameter": m,
        "launch": start,
        "x_v_ray": reference.tolist(),
        "q_ray": ray[:, 1].tolist(),
        "x_v_metric": path.tolist(),
        "metric_minus_ray": (path - reference).tolist(),
        "levels": {},
    }
    a0 = sqrt(1 - b0 * b0)
    w = np.arccos(a0 * np.cos(q0))
    axis = np.array([b0 * np.exp(1j * q0), a0 * np.exp(-1j * q0) - np.exp(-1j * w)])
    for L in (128, 256, 512):
        j = np.arange(-3 * L, 3 * L)
        x = j / L
        z = axis[:, None] * np.exp(1j * q0 * j - (j - L * x0) ** 2 / (4 * L))
        z /= np.linalg.norm(z)
        samples = []
        for tick in range(3 * L // 2 + 1):
            if tick % (L // 4) == 0:
                p = abs(z) ** 2
                center = float(p.sum(0) @ x)
                current = float(p[0].sum() - p[1].sum())
                q = float(np.angle(np.vdot(z[:, :-1], z[:, 1:])))
                samples.append([center, current, q, float(p.sum() - 1)])
            if tick == 3 * L // 2:
                break
            b = field(kind, m, (tick + 1) / L, x)[0]
            a = np.sqrt(1 - b * b)
            left, right = np.roll(z[0], 1), np.roll(z[1], -1)
            z = np.array([a * left - b * right, b * left + a * right])
        values = np.asarray(samples)
        row["levels"][L] = {
            "x_current_q_normerror": samples,
            "max_errors": abs(
                values - np.column_stack((reference, ray[:, 1], np.zeros(7)))
            )
            .max(0)
            .tolist(),
        }
    return row


def run():
    rows = []
    for kind, params in (
        ("time", (1.0, 0.65)),
        ("static", (1.0, 0.65)),
        ("mixed", (1.0, 0.65)),
        ("paired", (0.0, 0.6)),
    ):
        for m in params:
            for start in (0.4, -0.4, 1.0, -1.0) if kind == "mixed" else (0.4, -0.4):
                row = compute(kind, m, start)
                rows.append(row)
                print(
                    kind,
                    m,
                    start,
                    *np.round(
                        row["x_v_ray"][-1]
                        + row["metric_minus_ray"][-1]
                        + row["levels"][512]["max_errors"][:2],
                        8,
                    ),
                )
    doc = {
        "times": (np.arange(7) / 4).tolist(),
        "launch": "±.4 velocity or ±1 for q=±π/2",
        "parameter": "m, except paired uses denominator parameter 0 or .6",
        "rows": rows,
    }
    (OUT / "dynamic_cone.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
