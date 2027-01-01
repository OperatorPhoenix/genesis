"""Finite reciprocal section vs averaged scalar motion. No raw graph evolution."""

import numpy as np
from scipy.integrate import solve_ivp

from .audit import write
from .stock_filter import require

SH = (4, 2, 2)
X, Y, Z = np.indices(SH).reshape(3, -1)
P = np.eye(16) / 4
for axis in range(3):
    for sign in (-1, 1):
        P += np.roll(np.eye(16).reshape(*SH, 16), sign, axis).reshape(16, 16) / 8
B = P / 2
BANDS, BASIS = np.linalg.eigh(B)
BANDS = np.rint(8 * BANDS) / 8
LIMIT = 0.04
END = 2.5


def launch(fraction, hands):
    high = (1j) ** X
    low = (-1.0) ** (X + Y + Z)
    if fraction is None:
        waves = [(-1.0) ** (X + Y), 0 * low]
        cosines = [0, 0]
    else:
        waves = [np.sqrt(fraction) * high, np.sqrt(1 - fraction) * low]
        cosines = [3 / 8, -1 / 4]
    w = sum(waves)
    lag = sum(
        f * (c - 1j * h * np.sqrt(1 - c * c)) for f, c, h in zip(waves, cosines, hands)
    )
    g = 0.23 * (-1.0) ** Y + 0.11 * high.real
    glag = 0.17 * (-1.0) ** Z - 0.13 * high.imag
    require(
        abs(g.mean()) + abs(glag.mean()) < 1e-14 and np.linalg.norm(P @ g - glag) > 0.1,
        "moving centered scalar",
    )
    return w, lag, g, glag


def actions(w, lag):
    a, b = BASIS.T @ w / 4, BASIS.T @ lag / 4
    power = (abs(a) ** 2 + abs(b) ** 2 - 2 * BANDS * (a.conj() * b).real) / (
        2 * np.sqrt(1 - BANDS**2)
    )
    return np.array([power[BANDS == j / 8].sum() for j in range(-2, 5)])


def reference(I, v):
    bands = np.arange(-2, 5) / 8

    def force(a):
        c = bands + 2 * a
        return 2 * (c / np.sqrt(1 - c * c)) @ I

    def edge(t, y):
        return LIMIT - abs(y[0])

    edge.terminal = True
    sol = solve_ivp(
        lambda t, y: [y[1], force(y[0])],
        (0, END),
        [0, v],
        events=edge,
        method="DOP853",
        rtol=1e-12,
        atol=1e-14,
        dense_output=True,
        max_step=0.025,
    )
    require(sol.success, "averaged interval")
    slope = 4 * ((1 - bands**2) ** (-1.5)) @ I
    require(
        abs((force(1e-6) - force(-1e-6)) / 2e-6 - slope) < 1e-8,
        "independent response derivative",
    )
    return sol, {
        "force": force(0),
        "slope": slope,
        "lower": 4 * sum(I),
        "exit": sol.t[-1] if sol.status else None,
        "final": sol.y[:, -1].tolist(),
    }


def trial(start, v, r, sol):
    w, lag, g, glag = start
    z, zm = r * w, r * lag
    F, Fm = r * g, r * (glag - v)
    q0 = (lag.conj() * w).imag.mean()
    obs = []
    guard = 0.0
    qerr = 0.0
    moving = []
    exit_time = None
    for n in range(round(END / r) + 1):
        a = F.mean()
        obs.append([n * r, a, (a - Fm.mean()) / r])
        moving.append(np.std(F) / r)
        qerr = max(qerr, abs((zm.conj() * z).imag.mean() / r**2 - q0))
        pz = B @ z
        num = F + P @ F + (z.conj() * pz).real
        T = num / (1 - abs(z) ** 2)
        guard = max(guard, np.max(np.abs([z, zm, F, Fm, num, T, F + Fm / 2])))
        if abs(a) >= LIMIT:
            exit_time = n * r
            break
        if guard >= 6 / 55 or n * r >= END:
            break
        zm, z = z, 2 * (pz + T * z) - zm
        Fm, F = F, 2 * (T - F) - Fm
    values = np.array(obs)
    common = values[values[:, 0] <= sol.t[-1]]
    predicted = sol.sol(common[:, 0]).T
    errors = abs(common[:, 1:] - predicted).max(axis=0)
    sample = np.unique(np.linspace(0, len(common) - 1, 33, dtype=int))
    return {
        "r": r,
        "exit": exit_time,
        "final": obs[-1],
        "guard_peak": guard,
        "scaled_charge_drift": qerr,
        "scaled_scalar_std_range": [min(moving), max(moving)],
        "peak_common_errors": errors.tolist(),
        "trace": np.column_stack((common[sample], predicted[sample])).tolist(),
    }


def main():
    cases = []
    specs = [(0.4, (1, -1), v) for v in [0, 0.02, -0.02]]
    specs += [
        (0.4, (-1, 1), 0.02),
        (0.4, (1, 1), 0.02),
        (0.4, (-1, -1), 0.02),
        (0.48, (1, -1), 0),
        (0.32, (1, -1), 0),
        (None, (1, 1), 0.02),
    ]
    specs.append((0.4, (-1, 1), 0.02))
    for index, (f, h, v) in enumerate(specs):
        start = launch(f, h)
        conjugate = index == len(specs) - 1
        if conjugate:
            start = launch(f, tuple(-sign for sign in h))
            start = (start[0].conjugate(), start[1].conjugate(), *start[2:])
        I = actions(*start[:2])
        expected = np.zeros(7)
        if f is None:
            expected[2] = 1
        else:
            expected[[0, 5]] = [(1 - f) * np.sqrt(15 / 16), f * np.sqrt(55 / 64)]
        require(np.allclose(I, expected, atol=1e-13, rtol=0), "mode normalization")
        sol, ref = reference(I, v)
        runs = [trial(start, v, 2.0**-k, sol) for k in range(7, 13)]
        cases.append(
            {
                "reverse_spatial_phase": conjugate,
                "high_fraction": f,
                "hands": h,
                "v": v,
                "I": I.tolist(),
                "scaled_charge": (start[1].conj() * start[0]).imag.mean(),
                "reference": ref,
                "runs": runs,
            }
        )
        print(
            f,
            h,
            v,
            ref["exit"],
            [(row["exit"], round(row["peak_common_errors"][0], 7)) for row in runs],
            flush=True,
        )
    reverse_error = max(
        np.max(abs(np.array(a["trace"])[:, :3] - np.array(b["trace"])[:, :3]))
        for a, b in zip(cases[1]["runs"], cases[-1]["runs"])
    )
    require(
        reverse_error < 1e-13
        and abs(cases[1]["scaled_charge"] + cases[-1]["scaled_charge"]) < 1e-13,
        "full charge conjugation",
    )
    require(abs(cases[-2]["reference"]["slope"] - 4) < 1e-13, "saturated derivative")
    write(
        "slow_cell",
        {
            "conjugate_trace_error": reverse_error,
            "shape": SH,
            "limit": LIMIT,
            "horizon": END,
            "trace_columns": [
                "tau",
                "mean",
                "mean_backward_velocity",
                "ODE_mean",
                "ODE_velocity",
            ],
            "scope": "Paired section recurrence only. First sampled exit at absolute mean >= .04 or finite horizon. Errors through earlier stop. Signs index high and low temporal rotations. Null fraction denotes P=0 control. No claim of generic or native behavior.",
            "cases": cases,
        },
    )
    require(
        all(
            row["guard_peak"] < 6 / 55 and row["scaled_charge_drift"] < 1e-9
            for case in cases
            for row in case["runs"]
        ),
        "guard and charge",
    )


if __name__ == "__main__":
    main()
