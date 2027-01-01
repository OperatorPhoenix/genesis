"""Matched Gaussian starts in reduced wavework sections, without centering."""

import numpy as np

from .wavework import U, average, require, section, write


def symbol(side):
    c = np.cos(2 * np.pi * np.arange(side) / side)
    return (1 + c[:, None, None] + c[None, :, None] + c[None, None, :]) / 8


def advance(x, lag):
    # Leading index 0 is free, 1 is reciprocal. Component first inside each.
    y = 2 * x
    for i in (2, 3, 4):
        y += np.roll(x, 1, i)
        y += np.roll(x, -1, i)
    y /= 8
    z, w, f = x[1]
    a, b, g = y[1]
    t = (f + g + (z * a + w * b) / 2) / (1 - z * z - w * w)
    y[0, 2] *= 2
    a += 2 * t * z
    b += 2 * t * w
    g[:] = 2 * (t - f)
    return y - lag, np.max(abs(t))


def rms(x):
    return np.sqrt(np.mean(x * x))


def trial(n, seed, limit):
    r = 1 / n**2
    side = 2 * n + 3
    init = np.random.default_rng(seed).standard_normal((6, side, side, side)) * r
    x, lag = [np.stack([u, u]) for u in np.split(init, 2)]
    c = symbol(side)
    prev = np.zeros_like(c)
    cur = np.ones_like(c)
    forced = velocity = peak = 0.0
    result = []
    for j in range(1, n + 1):
        # Two independent carrier hands, unit variance in both time slots.
        velocity += 4 * r * np.mean(c * (cur**2 + prev**2))
        forced += velocity
        prev, cur = cur, 2 * c * cur - prev
        new, t = advance(x, lag)
        peak = max(peak, t, np.max(abs(x)), np.max(abs(new)))
        lag, x = x, new
        if j not in (n // 2, n):
            continue
        free, actual = x / r
        diff = actual - free
        target = limit * (j / n) ** 2
        a = free[2] + target > 0
        b = actual[2] > 0
        result.append(
            {
                "step": j,
                "peak": peak,
                "free_mean": free[2].mean(),
                "actual_mean": actual[2].mean(),
                "predicted": target,
                "finite_free_forcing": forced,
                "measured": diff[2].mean(),
                "residual_limit": rms(diff[2] - target),
                "residual_finite": rms(diff[2] - forced),
                "carrier_rms": rms(diff[:2]),
                "scalar_sign_mismatch": np.mean(a != b),
                "carrier_sign_mismatch": np.mean((actual[0] > 0) != (free[0] > 0)),
                "initial_final_positive": np.mean((init[2] > 0) & b),
                "positive": np.mean(b),
                "joint_excess": np.mean((init[2] > 0) & b)
                - np.mean(init[2] > 0) * np.mean(b),
            }
        )
    require(peak < U, "reduced slot guard")
    return {"N": n, "r": r, "side": side, "seed": seed, "samples": result}


def main():
    v = np.random.default_rng(201).standard_normal((5, 5, 5, 6)) * 0.005
    x, y = np.split(np.moveaxis(v, -1, 0), 2)
    nxt, _ = advance(np.stack([x, x]), np.stack([y, y]))
    err = np.max(abs(np.moveaxis(nxt[1], 0, -1) - section(v)[-1][..., :3]))
    err = max(
        err,
        np.max(abs(np.moveaxis(nxt[0] + y, 0, -1) - average(v[..., :3]) * [1, 1, 2])),
    )
    require(err < 1e-14, "reference and free")
    c = symbol(64)
    limit = np.mean(2 * c / (1 - c * c))
    rows = [trial(n, s, limit) for n in (10, 16, 24, 32) for s in (73710, 73711)]
    write(
        "weak_population",
        {
            "scope": "Reduced periodic sections. Spatial fractions from dependent sites. No TV or asymptotic inference.",
            "reference_error": err,
            "integral64": limit,
            "rows": rows,
        },
    )
    print(limit, err)
    for row in rows:
        print(
            row["N"],
            *[
                round(row["samples"][-1][k], 7)
                for k in (
                    "actual_mean",
                    "measured",
                    "finite_free_forcing",
                    "residual_limit",
                    "carrier_rms",
                    "scalar_sign_mismatch",
                    "joint_excess",
                )
            ],
        )


if __name__ == "__main__":
    main()
