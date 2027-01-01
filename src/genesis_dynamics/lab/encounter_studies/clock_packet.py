"""Linear, externally prescribed varying coin. No material or native clock premise."""

import json
from math import pi

import numpy as np
from scipy.integrate import solve_ivp

from .sign_gate import OUT, require


def medium(x, m):
    g = np.tanh(x)
    s = m * (0.55 + 0.17 * g)
    return s, np.sqrt(1 - s * s), m * 0.17 * (1 - g * g)


def ray(_, state, m):
    x, q = state
    s, u, ds = medium(x, m)
    h = np.sqrt(1 - (u * np.cos(q)) ** 2)
    return [u * np.sin(q) / h, -s * ds * np.cos(q) / (u * h)]


def metric(_, state, m):
    x, v = state
    s, u, ds = medium(x, m)
    log_a = ds / (s * u * u)
    log_u = -s * ds / (u * u)
    return [v, -u * u * log_a + (log_a + log_u) * v * v]


def packet(x0, q, m, L, steps):
    j = np.arange(-3 * L, 3 * L)
    s, u, _ = medium(j / L, m)
    si, ui, _ = medium(x0, m)
    w = np.arccos(ui * np.cos(q))
    coin = np.array([[ui, -si], [si, ui]]) * np.exp(1j * np.array([-q, q]))
    e, v = np.linalg.eig(coin)
    axis = v[:, np.argmin(abs(e - np.exp(-1j * w)))]
    z = axis[:, None] * np.exp(1j * q * j - (j - x0 * L) ** 2 / (4 * L))
    z /= np.linalg.norm(z)
    records = []
    for tick in range(steps[-1] + 1):
        if tick in steps:
            p = np.sum(abs(z) ** 2, axis=0)
            center = float(p @ (j / L))
            wave = np.vdot(z[:, :-1], z[:, 1:])
            require(abs(p.sum() - 1) < 1e-11, "norm")
            records.append(
                [
                    center,
                    float(np.angle(wave)),
                    float(np.sqrt(p @ (j / L - center) ** 2)),
                ]
            )
        if tick == steps[-1]:
            break
        a, b = np.roll(z[0], 1), np.roll(z[1], -1)
        z = np.array([u * a - s * b, s * a + u * b])
    return np.array(records)


def run():
    out = []
    x0 = -0.25
    times = np.arange(7) / 4
    for m in (1.0, 0.65):
        for q in (pi / 2, -pi / 2, 0.9, -0.9):
            vel = ray(0, [x0, q], m)[0]

            def integrate(fun, state, m=m):
                return solve_ivp(
                    fun,
                    [0, 1.5],
                    state,
                    args=(m,),
                    t_eval=times,
                    method="DOP853",
                    rtol=1e-12,
                    atol=1e-14,
                ).y.T

            target = integrate(ray, [x0, q])
            geodesic = integrate(metric, [x0, vel])
            err = float(np.max(abs(target[:, 0] - geodesic[:, 0])))
            require(err < 1e-10, "same metric")
            row = {
                "mass": m,
                "q": q,
                "ray": target.tolist(),
                "metric": geodesic.tolist(),
                "metric_error": err,
                "levels": {},
            }
            for L in (128, 256, 512):
                values = packet(x0, q, m, L, (times * L).astype(int))
                errors = np.max(abs(values[:, :2] - target), axis=0)
                row["levels"][L] = {
                    "x_q_sd": values.tolist(),
                    "max_errors": errors.tolist(),
                }
            out.append(row)
            print(
                m,
                round(q, 4),
                vel,
                target[-1],
                err,
                [round(z["max_errors"][0], 7) for z in row["levels"].values()],
                errors[1],
            )
    doc = {"B": ".55+.17 tanh x", "x0": x0, "times": times.tolist(), "rows": out}
    (OUT / "clock_packet.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
