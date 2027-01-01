"""Native compact words and exact arithmetic at the first common emission only."""

import numpy as np

from .flash_drift import velocity
from .joint_turn import C, F, T, current, launch, require, rule, transport, wave, write
from .latent_turn import direct, inverse
from .sign_score import evolve

J = np.arange(-48, 48)


def drift(z):
    # Infinite-line inverse H on the finite support of the free quadratic forms.
    time = transport(z) - F(3, 10) * (np.roll(z, 1, 1) + np.roll(z, -1, 1))
    grad = F(3, 10) * (np.roll(z, -1, 1) - np.roll(z, 1, 1))
    q = sum(
        sum(time[:, i] * grad[:, j]) * F(5, 4) * F(1, 9) ** (abs(i - j) // 2)
        for i in np.flatnonzero(time.any(0)).tolist()
        for j in np.flatnonzero(grad.any(0)).tolist()
        if (i - j) % 2 == 0
    )
    return -q / (z * z).sum()


def reference(u, rev):
    word = np.kron([1, 1, 1, -1][:: -1 if rev else 1], [1, 1, -1])
    z = np.full((2, len(J)), F(0), object)
    for i, k in enumerate(word):
        amp = F(11 * int(k), 5000)
        z[:, 48 + 2 * i] = [F(3, 5) * amp, F(4, 5) * amp]
        z[:, 49 + 2 * i] = [F(13, 20) * amp, F(13, 20) * amp * u]
    a = inverse(z)
    r, s = F(14, 100), F(135, 1000)
    margins = []
    for t in range(7):
        if t % 2 == 0:
            h = 16 * r * r * (a * a).sum(0) / (C + 32 * (F(6, 5) * r - T) ** 2) - T
            if t < 6:
                require(max(h) < 0, "early")
                margins.append(-max(h))
            a = transport(a)
        r, s = (
            10 * s / (C + 50 * (F(6, 5) * s - T)),
            40 * r * r / (C + 152 * (F(6, 5) * r - T) ** 2),
        )
    idx = np.flatnonzero(h > 0)
    require(len(idx) == 3 and len(set(h[idx])) == 1, "flashes")
    y = a.copy()
    for i in idx:
        f = h[i]
        y[:, i] = (
            np.array([[1 - f * f, 2 * f], [-2 * f, 1 - f * f]]) @ a[:, i] / (1 + f * f)
        )
    diff = direct(y) - direct(a)
    power = (transport(y) ** 2 - transport(a) ** 2).sum(0)
    require(
        set(J[np.flatnonzero(power)]) == {j + t for j in J[idx] for t in (-1, 1)},
        "support",
    )
    return z, a, y, idx, h, min(*margins, min(abs(h))), diff, drift(y) - drift(a), power


def trial(st, u, rev):
    z, a, y, idx, h, margin, d, v, local = reference(u, rev)
    _, init = launch(z.astype(float))
    frames = evolve(st, init, 10)
    require(
        not frames[:7, :, 22].any()
        and np.array_equal(np.flatnonzero(frames[7, :, 22]), idx),
        "field",
    )
    require(
        max(abs(frames[:, [0, -1], 22]).ravel()) == 0 and frames[:, :, :22].min() > 0,
        "guard",
    )
    blank = frames[7].copy()
    blank[:, 22] = 0
    cut = evolve(st, blank, 3)
    hist = np.array(
        [wave(q[:, 8:16] if i % 2 else q[:, :8]) for i, q in enumerate(frames)]
    )
    ep = current(hist[8]) - current(hist[7])
    power = (hist[10] ** 2 - wave(cut[-1, :, :8]) ** 2).sum(0)
    vel = [velocity(w) for w in hist[7:9]]
    exact_foot = np.flatnonzero(local)
    require(
        set(np.flatnonzero(abs(power) > 1e-16)) == set(exact_foot), "native footprint"
    )
    require(
        max(abs(hist[7] - a.astype(float)).max(), abs(hist[8] - y.astype(float)).max())
        < 1e-14,
        "wave",
    )
    require(abs(power - local.astype(float)).max() < 1e-16, "A10")
    require(
        max(abs(ep - d)) < 1e-16 and abs(vel[1] - vel[0] - float(v)) < 1e-11, "currents"
    )
    return (
        {
            "centers": J[idx].tolist(),
            "height": float(h[idx[0]]),
            "margin": float(margin),
            "guard": float(frames[:, :, :22].min()),
            "footprint": J[exact_foot].tolist(),
            "actual": power[exact_foot].tolist(),
            "native_EP": [np.asarray(current(w), float).tolist() for w in hist[7:9]],
            "delta": np.asarray(ep, float).tolist(),
            "exact_delta": np.asarray(d, float).tolist(),
            "free_drift": vel,
            "drift_change": float(v),
            "later_h": [int(np.count_nonzero(q[:, 22])) for q in frames[8:]],
        },
        hist[:8].reshape(16, -1),
        frames[7, :, 22],
        d,
        v,
        drift(a),
        direct(a),
    )


def run():
    _, st = rule(96, "base")
    rows = []
    f = max(reference(F(0), False)[4])
    for u in (F(0), F(1, 2), F(-1, 2), -f):
        (p, a, h, d, v, va, ca), (q, b, k, e, w, vb, cb) = [
            trial(st, u, rev) for rev in (False, True)
        ]
        err = max(
            abs(np.correlate(x, y, "full") - np.correlate(X, Y, "full")).max()
            for x, X in zip(a, b)
            for y, Y in zip(a, b)
        )
        diff = d - e
        expected = F(11594583, 156250000000000) * f * (u + f) / (1 + f * f)
        require(
            diff[0] == diff[1] == expected
            and diff[2] == 0
            and va == vb
            and (ca == cb).all(),
            "exact split",
        )
        native = p["free_drift"][1] - q["free_drift"][1]
        require(abs(native - float(v - w)) < 1e-13 and v != w, "drift split")
        print(
            float(u),
            p["delta"],
            np.array(p["delta"]) - q["delta"],
            diff.astype(float),
            float(v - w),
            p["margin"],
            p["height"],
            p["later_h"],
            err,
        )
        require(err < 1e-15 and max(abs(np.sort(h) - np.sort(k))) < 1e-16, "summaries")
        rows.append(
            {
                "u": float(u),
                "forecast_zero_miss": bool(u == 0 and expected != 0),
                "exact_equal": bool(expected == 0),
                "native_split": native,
                "words": [p, q],
                "cross": float(err),
                "histogram": float(abs(np.sort(h) - np.sort(k)).max()),
                "exact_split": diff.astype(float).tolist(),
                "drift_split": float(v - w),
            }
        )
    write("compact_read", {"rows": rows})


if __name__ == "__main__":
    run()
