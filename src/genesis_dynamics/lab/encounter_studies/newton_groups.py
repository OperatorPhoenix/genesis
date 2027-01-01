"""Point-mass Newton control for an unresolved doublet. No lattice evolution."""

from math import pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp

from .audit import write
from .stock_filter import require

T = 2 * pi / sqrt(3)
TARGET = 1 + 1 / 6


def integrate(d, outer, tol, samples):
    """Unit masses, Cartesian positions and velocities, last coordinate integrated clock."""
    count = 3 if outer else 2
    offset = 1 / 3 if outer else 0
    x = np.zeros((count, 2))
    v = x.copy()
    x[:2, 0] = offset + np.array([d, -d]) / 2
    v[:2, 1] = sqrt(3) * offset + np.array([1, -1]) / sqrt(2 * d)
    if outer:
        x[2, 0] = -2 / 3
        v[2, 1] = -2 / sqrt(3)
    initial = np.r_[x.ravel(), v.ravel(), 0.0]
    pairs = [(i, j) for i in range(count) for j in range(i)]

    def rhs(t, state):
        a = state[: 2 * count]
        vel = state[2 * count : -1]
        out = np.zeros_like(state)
        out[: 2 * count] = vel
        acc = out[2 * count : -1]
        out[-1] = vel[:4] @ vel[:4] / 4
        for i, j in pairs:
            dx = a[2 * i] - a[2 * j]
            dy = a[2 * i + 1] - a[2 * j + 1]
            inv = 1 / sqrt(dx * dx + dy * dy)
            out[-1] += inv if i == 1 else inv / 2
            force = inv**3
            acc[2 * i] -= dx * force
            acc[2 * j] += dx * force
            acc[2 * i + 1] -= dy * force
            acc[2 * j + 1] += dy * force
        return out

    ts = np.linspace(0, T, samples + 1)
    sol = solve_ivp(
        rhs, (0, T), initial, method="DOP853", t_eval=ts, rtol=tol, atol=tol * 1e-3
    )
    require(sol.success and sol.t[-1] == T, "full outer interval")
    z = sol.y[:-1].T.reshape(-1, 2, count, 2)
    x, v = z[:, 0], z[:, 1]

    def norm(a):
        return np.linalg.norm(a, axis=-1)

    energy = (v * v).sum((1, 2)) / 2 - sum(
        1 / norm(x[:, i] - x[:, j]) for i, j in pairs
    )
    sep = norm(x[:, 0] - x[:, 1]) / d
    clock = sol.y[-1, -1] / T
    data = {
        "evaluations": sol.nfev,
        "grid_intervals": samples,
        "r_over_d": [sep.min(), sep.max()],
        "energy0": energy[0],
        "max_abs_energy_drift": abs(energy - energy[0]).max(),
        "clock": clock,
        "subtracted": clock - 5 / (4 * d),
    }
    if outer:
        ref = np.stack((np.cos(sqrt(3) * ts), np.sin(sqrt(3) * ts)), axis=1)
        group = x[:, :2].mean(axis=1)
        delta = group - x[:, 2] - ref
        data.update(
            max_relative_vector_error=norm(delta).max(),
            max_group_center_error=norm(group - ref / 3).max(),
            final_relative_error=delta[-1].tolist(),
            signed_clock_error=data["subtracted"] - TARGET,
        )
    return data


def main():
    trials = []
    for d in (0.1, 0.05, 0.025):
        for tol, samples in [(1e-10, 16384), (5e-13, 65536)]:
            triple, solo = [integrate(d, o, tol, samples) for o in (True, False)]
            diff = triple["clock"] - solo["clock"]
            trials.append(
                {
                    "d": d,
                    "rtol": tol,
                    "triple": triple,
                    "isolated": solo,
                    "measured_difference": diff,
                    "measured_error": diff - TARGET,
                }
            )
            print(d, tol, triple, solo["subtracted"], flush=True)
    write(
        "newton_groups",
        {
            "scope": "Newton point masses only. No lattice, formation or stability test. Maxima and ranges sampled. Clock integrated as an ODE coordinate.",
            "G": 1,
            "masses": [1, 1, 1],
            "period": T,
            "outer_target": TARGET,
            "orientation": "heavy minus light and first minus second start +x, velocities +y; total barycenter at rest",
            "method": "DOP853 atol=rtol/1000",
            "trials": trials,
        },
    )
    for row in trials[1::2]:
        require(
            abs(row["isolated"]["subtracted"]) < 1e-6
            and row["triple"]["max_abs_energy_drift"] < 1e-6,
            "isolated clock and triple energy checks",
        )


if __name__ == "__main__":
    main()
