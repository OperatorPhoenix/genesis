"""First paired-rail failures in reduced five-stage sections with iid starts."""

from types import FunctionType

import numpy as np
from scipy.integrate import solve_ivp

from .wavework import U, energy, require, section, write

SEEDS = (48101, 48102, 48103)
SIZES = (4, 6, 8, 10, 12)
LIMIT = 3
NAMES = ("x", "y", "F", "xlag", "ylag", "G")
CHANNELS = (
    NAMES + ("x1", "x2", "y1", "y2", "F1", "F2"),
    NAMES + ("Bx", "By", "PF"),
    NAMES + ("Bx", "By", "N"),
    NAMES + ("Bx", "By", "T", "F+G/2"),
    NAMES,
)


def symbol(L):
    c = np.cos(2 * np.pi * np.arange(L) / L)
    return (1 + c[:, None, None] + c[None, :, None] + c[None, None, :]) / 8


def forecast(L, initial=None):
    b = symbol(L)
    if initial is None:
        a0 = v0 = 0.0
        weights = 4 / np.sqrt(1 - b * b)
    else:
        a0 = initial[..., 2].mean()
        v0 = (initial[..., 2] - initial[..., 5]).mean() * L**3
        x, y, u, v = (
            np.fft.fftn(
                initial[..., [0, 1, 3, 4]], axes=(0, 1, 2), norm="ortho"
            ).transpose(3, 0, 1, 2)
            * L**3
        )
        c = b + 2 * a0
        weights = (
            abs(x) ** 2
            + abs(y) ** 2
            + abs(u) ** 2
            + abs(v) ** 2
            - 2 * c * (x * u.conj() + y * v.conj()).real
        ) / np.sqrt(1 - c * c)

    def ode(t, state):
        c = b + 2 * state[0]
        return [state[1], np.mean(weights * c / np.sqrt(1 - c * c))]

    def hit(t, state):
        return U / 2 - abs(state[0])

    hit.terminal = True
    sol = solve_ivp(
        ode,
        [0, LIMIT],
        [a0, v0],
        events=hit,
        dense_output=True,
        method="DOP853",
        max_step=0.025,
        atol=1e-13,
        rtol=1e-11,
    )
    require(sol.success, "slow equation")
    return {
        "L": L,
        "a0": a0,
        "v0": v0,
        "acceleration": ode(0, [a0, v0])[1],
        "twice_action": weights.mean(),
        "hit": bool(sol.t_events[0].size),
        "time": sol.t[-1],
        "mean": sol.y[0, -1],
        "velocity": sol.y[1, -1],
    }, sol.sol


def run(L, start):
    stages = FunctionType(section.__code__, dict(section.__globals__, SH=(L,) * 3))
    size = L**3
    x = start
    peak = [np.zeros(len(names)) for names in CHANNELS]
    totals = energy(x)
    charge = totals["charge"]
    max_z = max_l2 = running = drift = 0.0
    trace = []
    for n in range(LIMIT * size + 1):
        mean = x[..., 2].mean()
        speed = (x[..., 2] - x[..., 5]).mean() * size
        z = np.hypot(x[..., 0], x[..., 1]) * size
        max_z = max(max_z, z.max())
        max_l2 = max(max_l2, np.sqrt(np.sum(z * z)))
        running += z.max() / np.sqrt(size)
        e = energy(x)
        drift = max(drift, abs(e["total"] - totals["total"]), abs(e["charge"] - charge))
        frame = [
            n,
            n / size,
            mean,
            speed,
            z.max(),
            np.sqrt(np.mean(z * z)),
            x[..., 2].min(),
            x[..., 2].max(),
        ]
        if n % max(1, size // 32) == 0:
            trace.append(frame)
        fail = None
        if n < LIMIT * size:
            for i, row in enumerate(stages(x)):
                vals = abs(row)
                highs = vals.reshape(-1, row.shape[-1]).max(0)
                peak[i] = np.maximum(peak[i], highs)
                if highs.max() >= U:
                    loc = np.unravel_index(vals.argmax(), row.shape)
                    fail = {
                        "tick": 5 * n + i + 1,
                        "stage": i + 1,
                        "site": list(loc[:3]),
                        "value": row[loc],
                        "channels": [
                            name
                            for name, val in zip(CHANNELS[i], highs, strict=True)
                            if val >= U
                        ],
                        "bad_slots": np.count_nonzero(vals >= U),
                        "peaks": highs.tolist(),
                    }
                    break
        if fail or n == LIMIT * size:
            if trace[-1][0] != n:
                trace.append(frame)
            return {
                "initial_charge": charge,
                "initial_energy": totals["total"],
                "failure": fail,
                "n": n,
                "tau": n / size,
                "mean": mean,
                "velocity": speed,
                "trace": trace,
                "peaks": [v.tolist() for v in peak],
                "max_scaled_site": max_z,
                "max_scaled_l2": max_l2,
                "average_ratio": running / (n + 1),
                "drift": drift,
            }
        x = row
    raise RuntimeError("horizon")


def main():
    thermo = []
    for grid in (16, 32):
        pred, solution = forecast(grid)
        thermo.append(pred)
    print("continuum", thermo, flush=True)
    rows = []
    for L in SIZES:
        for seed in SEEDS:
            start = (
                np.random.default_rng(seed).uniform(
                    -np.sqrt(3), np.sqrt(3), (L, L, L, 6)
                )
                / L**3
            )
            pred, finite = forecast(L, start)
            plus = run(L, start)
            minus = run(L, start * [1, -1, 1, 1, -1, 1])
            same = (
                plus["failure"] == minus["failure"]
                and plus["trace"] == minus["trace"]
                and plus["peaks"] == minus["peaks"]
                and plus["initial_charge"] == -minus["initial_charge"]
            )
            for record in (plus, minus):
                for label, model, end in (
                    ("finite", finite, pred["time"]),
                    ("bulk", solution, thermo[-1]["time"]),
                ):
                    data = np.array(record["trace"])
                    keep = data[:, 1] <= end
                    err = abs(data[keep, 2:4] - model(data[keep, 1]).T)
                    record[label] = {
                        "max_trace_errors": err.max(0).tolist(),
                        "time_difference": record["tau"] - end
                        if record["failure"]
                        else None,
                    }
            print(
                L,
                seed,
                plus["n"],
                plus["failure"] and plus["failure"]["channels"],
                plus["tau"],
                pred["time"],
                plus["average_ratio"],
                same,
                flush=True,
            )
            rows.append(
                {
                    "L": L,
                    "seed": seed,
                    "prediction": pred,
                    "mirror_equal": same,
                    "plus": plus,
                    "minus": minus,
                }
            )
    write(
        "bulk_flight",
        {
            "scope": "Reduced section equations only. Stop at first invalid paired contrast or slow time 3. No centering. tau is last admissible section at start of failed step. No forecasts extrapolated for trace errors.",
            "distribution": "PCG64 iid uniform [-sqrt(3),sqrt(3)] divided by L cubed, xyF and lags, mirror both y signs",
            "U": U,
            "channels": CHANNELS,
            "trace": "n,tau,mean,velocity,max_scaled_site,scaled_RMS,Fmin,Fmax",
            "thermo": thermo,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
