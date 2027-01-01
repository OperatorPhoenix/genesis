"""Recover scalar slots from carrier-only histories on the native reciprocal cell."""

import numpy as np

from .wavework import (
    SH,
    Reciprocal,
    average,
    contrast,
    energy,
    put,
    require,
    section,
    write,
)


def history(g, step, state, n):
    zero = g.blank()
    raw = zero.copy()
    put(raw, g.banks[0], state)
    rows = []
    peak = 0.0
    low = raw.min()
    for t in range(n + 1):
        rows.append(contrast(raw, g.banks[0], 6))
        if t == n:
            break
        for h, stage in enumerate(section(state)):
            target = zero.copy()
            put(target, g.banks[(h + 1) % 5], stage)
            raw = step.step(raw.ravel()).reshape(raw.shape)
            peak = max(peak, np.max(abs(raw - target)))
            low = min(low, raw.min())
        state = stage
    require(peak < 1e-10 and low > 0, "raw stages")
    return np.array(rows), {"peak": peak, "low": low, "states": np.array(rows).tolist()}


def decode(l, z, next_z):
    w = average(z)
    power = np.sum(z * z, axis=-1)
    if np.any(power <= 1e-28):
        return None
    t = np.sum(z * (next_z + l - w), axis=-1) / (2 * power)
    rhs = (1 - power) * t - np.sum(z * w, axis=-1) / 2
    symbol = (
        2
        + sum(
            2 * np.cos(2 * np.pi * axis / size)
            for axis, size in zip(np.indices(SH), SH, strict=True)
        )
    ) / 8
    f = np.fft.ifftn(np.fft.fftn(rhs) / (1 + symbol)).real
    return (
        f,
        t,
        np.sqrt(power.min()),
        np.max(abs(next_z + l - w - 2 * t[..., None] * z)),
    )


def main():
    g = Reciprocal()
    step, graph = g.compile()
    seed = 826031
    x = np.random.default_rng(seed).uniform(-0.001, 0.001, (*SH, 6))
    require(np.all(x != 0), "dense")
    a, full = history(g, step, x, 11)
    z = np.concatenate((a[:1, ..., 3:5], a[..., :2]))
    recovered = [decode(*z[t : t + 3]) for t in range(11)]
    errors = []
    for t, (f, tap, minimum, perp) in enumerate(recovered):
        lag = None if t == 10 else 2 * (tap - f) - recovered[t + 1][0]
        errors.append(
            [
                t,
                minimum,
                perp,
                np.max(abs(f - a[t, ..., 2])),
                None if lag is None else np.max(abs(lag - a[t, ..., 5])),
            ]
        )
    # Reflect G around the center of its H sphere at fixed F,z,l.
    y = x.copy()
    y[..., 5] = (
        2 * (average(x[..., 2]) + np.sum(x[..., :2] * x[..., 3:5], axis=-1)) - x[..., 5]
    )
    b, alt = history(g, step, y, 2)
    pos = np.zeros_like(x)
    pos[..., 2] = 0.001
    c, cz = history(g, step, pos, 2)
    d, dz = history(g, step, -pos, 2)
    controls = {
        "cost_delta": energy(y)["total"] - energy(x)["total"],
        "charge_delta": energy(y)["charge"] - energy(x)["charge"],
        "lag_delta": np.max(abs(y[..., 5] - x[..., 5])),
        "three": np.max(abs(b[:2, ..., [0, 1, 3, 4]] - a[:2, ..., [0, 1, 3, 4]])),
        "four": np.max(abs(b[2, ..., :2] - a[2, ..., :2])),
        "zero_carrier": np.max(abs(c[..., [0, 1, 3, 4]] - d[..., [0, 1, 3, 4]])),
        "zero_scalar_gap": np.max(abs(c[0, ..., 2] - d[0, ..., 2])),
    }
    controls["zero_peak"] = np.max(abs(c[..., :2]))
    controls["initial_exact_zero_check_failed"] = bool(
        np.all(c[1, ..., 0] ** 2 + c[1, ..., 1] ** 2 > 0)
    )
    controls["decode_min_norm_exclusive"] = 1e-14
    require(
        decode(*c[..., :2]) is None
        and controls["zero_carrier"] < 1e-12
        and max(abs(controls[k]) for k in ("cost_delta", "charge_delta", "three"))
        < 1e-12
        and controls["four"] > 1e-9,
        "missing information controls",
    )
    require(max(max(e[3], e[4] or 0) for e in errors) < 1e-9, "history recovery")
    print(graph["sha"], full["peak"], controls)
    print(
        min(e[1] for e in errors),
        max(e[3] for e in errors),
        max(e[4] for e in errors[:-1]),
    )
    write(
        "carrier_history",
        {
            "seed": seed,
            "graph": graph,
            "shape": SH,
            "dense": full,
            "lag_reflection": alt,
            "zero_plus": cz,
            "zero_minus": dz,
            "controls": controls,
            "errors": errors,
            "columns": "section min|z| perpendicular_residual F_error G_error",
            "scope": "Five native ticks per section, continuous dense n=0..11 plus observed initial lag. States x,y,F,lx,ly,G. Three consecutive carrier arrays for F, fourth for G. Last G untested. Separate controls launched from scratch; no sparse recovery or noise bound.",
        },
    )


if __name__ == "__main__":
    main()
