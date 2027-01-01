"""Four-walk necessary condition on active negative Product23. No stability test."""

import numpy as np

from .gap_mode import expected, require, rule, source, transport, wave, write


def floor(d, defect=0.0):
    require(0 <= d <= 1 + 1e-12 and defect >= 0, "domain")
    bound = np.sqrt(2 - 1.4 * np.sqrt(2) + 0.15 * d / np.sqrt(2))
    x = max(0.0, bound - defect)
    return bound, x / np.sqrt(4 - x * x)


def gate(z, h):
    z, h = np.asarray(z), np.asarray(h)
    require(
        z.shape == (5, 2, h.shape[-1])
        and h.shape == (4, z.shape[-1])
        and np.all(h >= 0),
        "clock",
    )
    N = (z[0] ** 2).sum()
    require(N > 0, "positive norm")
    w = np.array([transport(a) for a in z[:-1]])
    pred = (
        (1 - h * h)[:, None] * w
        + 2 * h[:, None] * np.stack((w[:, 1], -w[:, 0]), axis=1)
    ) / (1 + h * h)[:, None]
    require(np.linalg.norm(z[1:] - pred) < 1e-11 * np.sqrt(N), "negative turn")
    d = (((np.roll(z[:-1], 1, 2) - np.roll(z[:-1], -1, 2)) / 2) ** 2).sum() / (4 * N)
    cost = ((4 * h * h / (1 + h * h)) * (w * w).sum(1)).sum() / (4 * N)
    defect = np.linalg.norm(z[-1] + z[0]) / (2 * np.sqrt(N))
    bound, minimum = floor(d, defect)
    margin = np.sqrt(cost) + defect - bound
    require(margin >= -1e-12 and h.max() >= minimum - 1e-12, "turn floor")
    return {
        "D": d,
        "cost": cost,
        "defect": defect,
        "margin": margin,
        "peak": h.max(),
        "floor": minimum,
        "exact_floor": floor(d)[1],
    }


def launch(z, h, *, active_wedge, empty_odd):
    """Only uses t0. Assumes active A, .1 <= rA <= .15, uA >= 1.199 rA and odd A dark."""
    if not active_wedge or not empty_odd:
        return None
    z, h = np.asarray(z), np.asarray(h)
    require(
        h.ndim == 1 and len(h) >= 8 and z.shape == (2, len(h)) and np.all(h >= 0),
        "launch shape",
    )
    x, y = z**2
    n = (x + y).sum()
    if not 0 < n < 2.05:
        return None
    d = np.linalg.norm(
        0.64 * z - 0.18 * (np.roll(z, 2, 1) + np.roll(z, -2, 1))
    ) / np.sqrt(n)
    power = []
    fields = []
    for t in range(7):
        m = t // 2
        if t % 2:
            p = np.zeros_like(h)
        elif not m:
            p = x + y
        else:
            p = sum(np.roll(x, m - 2 * i) + np.roll(y, m - 2 * i - 2) for i in range(m))
        power.append(p)
        s = np.roll(h, 1) + np.roll(h, -1)
        # Increasing in s since 16*.15**2*2.05 < 16/11. Fractional linear in rA squared.
        h = np.maximum.reduce(
            [
                (s + 16 * w * w * p) / (16 / 11 + s + 32 * (1.199 * w) ** 2)
                for w in (0.1, 0.15)
            ]
        )
        fields.append(h)
    peaks = np.max(fields[::2], axis=1)
    lower = 2 * np.arcsin(min(1.0, d))
    upper = 2 * np.arctan(peaks).sum()
    return (
        {
            "d": d,
            "peak_floor": np.tan(lower / 8),
            "peaks": peaks.tolist(),
            "angle_lower": lower,
            "angle_upper": upper,
            "coarse_lower": 2 * d + d**3 / 3,
            "coarse_upper": 2 * peaks.sum(),
            "defect_floor": np.sin(max(0.0, lower - upper) / 2),
            "eligible": bool(lower <= upper + 1e-12),
        },
        power,
        fields,
    )


def run():
    state = expected(source(), 0)
    _, st = rule(len(state), "base")
    rows = {}
    for label in ("clock", "phase"):
        q = state.copy()
        if label == "phase":
            q[64, 4:8] = q[64, [5, 4, 7, 6]]
        z, h = [wave(q[:, :8])], []
        require(np.linalg.norm(wave(q[:, 8:16])) < 1e-13, "empty B")
        result, powers, fields = launch(
            z[0], q[:, 22], active_wedge=True, empty_odd=True
        )
        free = z[0]
        for _ in range(4):
            free = transport(free)
        require(
            abs(result["d"] - np.linalg.norm(free + z[0]) / (2 * np.linalg.norm(z[0])))
            < 1e-13,
            "free identity",
        )
        for i in range(8):
            if i < 7:
                r = (q[:, 0] - q[:, 1]) / 2
                require(
                    r.min() >= 0.1 and r.max() <= 0.15 and np.all(q[:, 0] >= 2.199 * r),
                    "wedge",
                )
                require(
                    np.all((wave(q[:, :8]) ** 2).sum(0) <= powers[i] + 1e-13),
                    "power cap",
                )
            q = st.step(q.ravel()).reshape(q.shape)
            require(q[:, :22].min() > 0, "active")
            if i < 7:
                require(np.all(q[:, 22] <= fields[i] + 1e-13), "field cap")
            if i % 2:
                z.append(wave(q[:, :8]))
            else:
                h.append(q[:, 22])
        rows[label] = gate(z, h)
        require(rows[label]["defect"] >= result["defect_floor"] - 1e-12, "defect bound")
        rows[label]["launch"] = result
    # Prescribed spatially uniform walk, no native field recurrence asserted.
    angle = np.pi * np.arange(5) / 4
    flat = np.stack((np.cos(angle), np.sin(angle)), axis=1)[:, :, None] * np.ones(8)
    rows["harmonic"] = gate(
        flat, np.full((4, 8), np.tan((np.arctan2(0.8, 0.6) - np.pi / 4) / 2))
    )
    require(
        abs(rows["harmonic"]["margin"]) < 1e-12 and rows["clock"]["defect"] < 1e-12,
        "controls",
    )
    write("turn_floor", rows)
    print(rows)


if __name__ == "__main__":
    run()
