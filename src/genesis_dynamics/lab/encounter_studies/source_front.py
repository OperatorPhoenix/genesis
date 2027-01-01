"""Outgoing occupied fronts per incident power. Paired tangent versus complex-step, no finite subtraction."""

import numpy as np

from .dark_force import c, raw, require, start, step, tau, write
from .gap_recoil import transport, turn


def tangent(q, d, incident, t):
    r, s, h, a, _ = q
    dr, ds, dh, da, db = d
    u, v = 1.2 * r - tau, 1.2 * s - tau
    h2 = 1 + h * h
    load = c + 50 * v * h2 + 40 * v * h
    rn = 10 * s * h2 / load
    drn = (
        10 * ds * h2
        + 20 * s * h * dh
        - rn * ((50 * h2 + 40 * h) * 1.2 * ds + (100 * h + 40) * v * dh)
    ) / load
    l, j = np.roll(r, 1), np.roll(r, -1)
    dl, dj = np.roll(dr, 1), np.roll(dr, -1)
    f, g = np.roll(u, 1), np.roll(u, -1)
    denom = c + 152 * f * g
    dsn = (
        40 * (dl * j + l * dj) - 40 * l * j * 152 * 1.2 * (dl * g + f * dj) / denom
    ) / denom
    p = (a * a).sum(0)
    dp = (incident * incident).sum(0) if t % 2 else 2 * (a * da).sum(0)
    near = np.roll(h, 1) + np.roll(h, -1)
    dn = np.roll(dh, 1) + np.roll(dh, -1)
    den = c + near + 32 * u * u
    y = (near + 16 * r * r * p) / den
    dhn = np.where(
        y > tau,
        (dn + 32 * r * dr * p + 16 * r * r * dp - y * (dn + 76.8 * u * dr)) / den,
        0,
    )
    nxt = step(q)
    x, y = nxt[3]
    dan = turn(db, -h) + 2 * dh * np.stack([y, -x]) / h2
    return (
        nxt,
        (drn, dsn, dhn, dan, transport(da)),
        transport(incident) if t % 2 else turn(incident, -h),
    )


def budgets(z, n):
    return (z.reshape(2, -1, 2)).sum((0, 1))[[n % 2, 1 - n % 2]]


def trial(side):
    size = 1024
    o = size // 2
    q = raw(start(size))
    d = tuple(np.zeros_like(x) for x in q)
    incident = np.zeros_like(q[3])
    incident[int(side > 0), o + side * 22] = 1
    eta = 1e-24
    test = (*q[:4], incident * np.sqrt(eta * 1j))
    channel = int(side < 0)
    base = budgets(q[3] ** 2, 0)
    traces = [[], []]
    opposite = [[], []]
    port = []
    cross_error = 0.0
    dp = power = err = 0.0
    for t in range(512):
        q, d, incident = tangent(q, d, incident, t)
        test = step(test)
        if t % 2 == 0:
            continue
        n = (t + 1) // 2
        dp = max(dp, abs(budgets(2 * d[3] * q[3], n)).max())
        power = max(power, abs(budgets(q[3] ** 2, n) - base).max())
        if n <= 25:
            port.append(d[3][1 - channel, o - side * 19])
        for k in (0, 1):
            if n >= 24 + k:
                target = o - side * (n - 5 - k)
                value = d[3][1 - channel, target]
                opposite[k].append(value)
                cross_error = max(
                    cross_error,
                    abs(test[3][1 - channel, target].imag / eta / value - 1),
                )
            if n < 6 + k:
                continue
            j = o + side * (n + 13 - k)
            val = d[3][channel, j]
            traces[k].append(val)
            err = max(err, abs(test[3][channel, j].imag / eta / val - 1))
    ratios = [abs(np.array(a[1:]) / a[:-1] - 0.6).max() for a in traces]
    cross_ratios = [abs(np.array(a[1:]) / a[:-1] - 0.6).max() for a in opposite]
    require(
        not any(port[:-2])
        and max(port[-2:]) < 0
        and max(cross_ratios) < 1e-12
        and cross_error < 1e-10,
        "opposite front",
    )
    rec = {
        "opposite": {
            "port_even_ticks_from_2": port,
            "fronts": port[-2:],
            "ratio_errors": cross_ratios,
            "relative_crosscheck": cross_error,
            "final": [a[-1] for a in opposite],
        },
        "side": side,
        "budgets": base.tolist(),
        "max_budget_error": power,
        "max_derivative": dp,
        "ratio_errors": ratios,
        "relative_crosscheck": err,
        "fronts": [a[0] for a in traces],
        "final": [a[-1] for a in traces],
        "last_tick": 512,
    }
    print(side, port[-2:], cross_ratios, cross_error)
    require(
        max(ratios) < 1e-12 and err < 1e-10 and dp < 1e-10 and power < 1e-10,
        "front check",
    )
    return rec


if __name__ == "__main__":
    write("source_front", {"rows": [trial(s) for s in (-1, 1)]})
