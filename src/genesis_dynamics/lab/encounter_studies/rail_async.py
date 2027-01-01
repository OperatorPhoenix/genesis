"""Sitewise directional map on the upper wall and uninterrupted raw comparisons."""

from unittest.mock import patch

import numpy as np

from . import wavework as wave
from .wavework import Reciprocal, U, put, require, write

tau = 2**-20
a = U + tau
A = U / 2

axes = (-3, -2, -1)


def P(x):
    return (2 * x + sum(np.roll(x, j, i) for j in (-1, 1) for i in axes)) / 8


def tangent(s, op=P, free=False):
    f, g, m, n, b, h = s
    hits = []

    def knee(x, j):
        w = np.zeros_like(x) if free else np.maximum((x + tau * j) / 2, 0)
        hits.append(w)
        return x - U * j - w, -a * j + w

    fc = f - A * (1 - a) * m
    N, d = knee(fc + op(fc), a**2 * (m + op(m) + U * (2 * b + op(b))))
    t, p = knee(N, d - 2 * (2 * U + 6 * U**2) * a**3 * b)
    j = -(a**3) * (m + n / 2)
    S = f + g / 2 - A * (1 - a + a * a) * (m + n / 2) - 1.5 * A * j
    load = 2 * (p - a * j)
    return np.stack(
        [
            2 * (t - S) - A * load,
            f - A * sum((-a) ** i for i in range(5)) * m,
            -a * load,
            -(a**5) * m,
            -a * (a**4 * (op(b) + h) + 2 * U * (a**4 * b + p)),
            -(a**5) * b,
        ]
    ), np.stack(hits)


def correction():
    M = tangent(np.eye(6), lambda x: x, True)[0]
    v = np.array([1.0, -1.0])
    u = np.r_[v, v @ M[:2, 2:] @ np.linalg.inv(np.eye(4) - M[2:, 2:])]
    impulses = np.array(
        [
            [-2 - 2 * U + 2 * A * a, 0, 2 * a * a, 0, 2 * a * a * U, 0],
            [-2 - 2 * A, 0, -2 * a, 0, -2 * a * U, 0],
        ]
    )
    return u, -impulses @ u


def panel(side):
    shape = (side,) * 3
    rng = np.random.default_rng(82201)
    patterns = rng.uniform(-1, 1, (2, 24, *shape))
    patterns -= patterns.mean(axis=axes, keepdims=True)
    i, j, k = np.indices(shape)
    modes = [
        (-1.0) ** (i + j + k),
        (-1.0) ** i,
        np.cos(np.pi * i / 2),
        side**3 * (i + j + k == 0) - 1,
    ]
    if side == 3:
        modes = [x - x.mean() for x in modes]
    extra = [(x / x.max(), v * x / x.max()) for x in modes for v in (0, 1, -1)]
    patterns = np.concatenate([patterns, np.moveaxis(extra, 0, 1)], 1)
    rows = [
        (i, v, m)
        for i in range(patterns.shape[1])
        for v in (0.005, 0.025, 0.1, 0.5, 1.0, 2.0)
        for m in (4.13, 4.71)
    ]
    rows.extend([(0, 1.0, 5 - 0.443139), (0, 1.0, 5 - 0.443128316466)])
    s = np.zeros((6, len(rows), *shape))
    for ix, (i, v, m) in enumerate(rows):
        scale = 1e-6 if ix >= len(rows) - 2 else 1
        s[0, ix] = scale * patterns[0, i] - m
        s[1, ix] = scale * patterns[1, i] - m - v
    return s, rows


def sweep(x, rows):
    u, loss = correction()
    require(min(loss) > 0, "monotone corrected velocity")

    size = len(rows)
    first = np.full(size, -1)
    last = first.copy()
    negative = first.copy()
    events = np.zeros(size, int)
    count = np.zeros((2, size), int)
    single = np.zeros(size, int)
    peak = np.zeros(size)
    masks = np.arange(size)
    err = 0.0
    end = np.zeros(size)
    done = first.copy()
    # On the three- and four-cubes |sin omega| >= sqrt(7)/4 off DC.
    # A free field mode has amplitude <= (|f|+|g|)/sin omega.
    # Stop only once this bound plus a tail allowance stays below zero.
    for t in range(12001):
        if not masks.size:
            break
        means = x.mean(axis=axes)
        v = u @ means
        end[masks] = v
        negative[masks[(v < 0) & (negative[masks] < 0)]] = t
        if t % 16 == 0:
            coeff = abs(np.fft.fftn(x[:2], axes=axes, norm="forward"))
            coeff[..., 0, 0, 0] = 0
            bound = coeff.sum((0, 2, 3, 4)) * 4 / np.sqrt(7)
            keep = ~(
                (means[0] + bound < -0.001)
                & (v < -1e-7)
                & (abs(x[2:]).max((0, 2, 3, 4)) < 1e-13)
            )
            done[masks[~keep]] = t
            masks = masks[keep]
            x = x[:, keep]
            v = v[keep]
            if not masks.size:
                break
        x, k = tangent(x)
        now = k.max((0, 2, 3, 4))
        ids = masks[now > 0]
        first[ids[first[ids] < 0]] = t
        last[ids] = t
        events[ids] += 1
        count[:, masks] += (k > 0).sum(axes)
        single[masks] += np.logical_xor(k[0] > 0, k[1] > 0).sum(axes)
        peak[masks] = np.maximum(peak[masks], now)
        err = max(err, abs(u @ x.mean(axis=axes) - v + loss @ k.mean(axis=axes)).max())
    require(err < 1e-10, "mean impulse identity")
    data = [
        {
            "pattern": i,
            "v": v,
            "m": m,
            "first": first[j],
            "last": last[j],
            "active_steps": events[j],
            "negative": negative[j],
            "stop": done[j],
            "hits": count[:, j].tolist(),
            "single": single[j],
            "peak": peak[j],
            "out": end[j],
            "gain": -end[j] / v,
        }
        for j, (i, v, m) in enumerate(rows)
    ]
    return data, {"correction": u.tolist(), "loss": loss.tolist(), "residual": err}


def native(step, g, s, r, n):
    raw = g.blank()
    f, g0 = s[:2]
    c = np.zeros((*s.shape[1:], 6))
    c[..., 2] = A + r * f
    c[..., 5] = A + r * g0
    base = g.banks[0]
    put(raw, base, c)
    u, _ = correction()
    trace = []
    for t in range(n):
        y = raw[..., base : base + 12].reshape(*s.shape[1:], 6, 2)
        means = (y.mean(-1) - U) / r
        contrasts = (y[..., 0] - y[..., 1]) / 2
        state = np.stack(
            [
                (contrasts[..., 2] - A) / r,
                (contrasts[..., 5] - A) / r,
                *np.moveaxis(means[..., [2, 5, 0, 3]], -1, 0),
            ]
        )
        row = {
            "t": t,
            "error": abs(state - s).max(),
            "native_speed": u @ state.mean(axis=axes),
            "tangent_speed": u @ s.mean(axis=axes),
        }
        s, k = tangent(s)
        row["hits"] = (k > 0).sum(axes).tolist()
        row["disagree"] = []
        row["minimum"] = 1.0
        for j in range(1, 6):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            row["minimum"] = min(row["minimum"], raw.min())
            if j in (3, 4):
                row["disagree"].append(
                    int(((raw[..., g.banks[j] + 17] == 0) != (k[j - 3] > 0)).sum())
                )
        trace.append(row)
    return {"r": r, "trace": trace}


def cell(side):
    x, rows = panel(side)
    data, summary = sweep(x, rows)
    print(summary)
    print(
        len(rows), sum(q["stop"] < 0 for q in data), sum(q["single"] > 0 for q in data)
    )
    for field in ("gain", "out", "active_steps", "negative", "last"):
        print(field, min(d[field] for d in data), max(d[field] for d in data))
    ids = [4, 7, 11, 294, 428, 432, 433]
    controls = []
    with patch.object(wave, "SH", (side,) * 3):
        g = Reciprocal()
        step, graph = g.compile()
        for j in ids:
            d = data[j]
            n = int(min(140, d["last"] + 17))
            if d["first"] >= n:
                continue
            for r in (1e-8, 1e-9):
                rec = native(step, g, x[:, j], r, n)
                rec["index"] = j
                trace = rec["trace"]
                print(
                    j,
                    r,
                    n,
                    max(q["error"] for q in trace),
                    sum(sum(q["disagree"]) for q in trace),
                )
                controls.append(rec)
    return {
        "graph": graph,
        "summary": summary,
        "rows": data,
        "native": controls,
        "scope": "First contact tangent, 12001-step cap. Last two cases use 1e-6 noise near T-only branch. Stop by conservative Fourier test in floating arithmetic. Negative stop means unresolved. Native limited to selected early windows. No universal exit inference.",
    }


def main():
    write("rail_async", {str(side): cell(side) for side in (3, 4)})


if __name__ == "__main__":
    main()
