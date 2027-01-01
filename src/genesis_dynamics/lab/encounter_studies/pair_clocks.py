"""Finite, initial-only clock pairs. No tuning or interventions during evolution."""

import numpy as np

from .gap_recoil import (
    expected,
    fixed,
    materialize,
    require,
    rule,
    source,
    step,
    wave,
    write,
)
from .gap_tracks import mirror


def reserve():
    write(
        "pair_reserved",
        {
            "gaps": [17, 23, 29],
            "separate_prior_newton_gap": 11,
            "phase": [1, 3, 10, 14],
            "kick": 3e-6,
            "opened": False,
        },
    )


def template(n, t, shift):
    z = np.zeros((8, n, 4))
    z[:, :, 0] = fixed(0)[1]
    z[:, n // 2 - 64 : n // 2 + 64] = source()
    v = np.roll(expected(z, t), shift, axis=0)
    return (
        (v[:, 0] - v[:, 1]) / 2,
        (v[:, 8] - v[:, 9]) / 2,
        v[:, 22],
        wave(v[:, :8]),
        wave(v[:, 8:16]),
    )


def mix(n, d, t):
    l = template(n, 0, 0)
    if d == 0:
        return template(n, t, 0) if t else l
    r = template(n, t, d)
    # Use the stronger local field's background, average ties.
    alpha = 0.5 + 0.5 * np.sign(l[2] - r[2])
    q = [alpha * a + (1 - alpha) * b for a, b in zip(l[:3], r[:3], strict=True)]
    for a, b in zip(l[3:], r[3:], strict=True):
        z = a + b
        for k in range(2):
            sl = slice(k, None, 2)
            target = (a[:, sl] ** 2 + b[:, sl] ** 2).sum()
            if target:
                z[:, sl] *= np.sqrt(target / (z[:, sl] ** 2).sum())
        q.append(z)
    return tuple(q)


def reflect(q):
    v = mirror(materialize(q))
    return (
        (v[:, 0] - v[:, 1]) / 2,
        (v[:, 8] - v[:, 9]) / 2,
        v[:, 22],
        wave(v[:, :8]),
        wave(v[:, 8:16]),
    )


def kick(q, site, e):
    z = tuple(a.copy() for a in q)
    a = max(z[3:], key=lambda v: np.linalg.norm(v[:, site]))
    u, v = np.cos(e), np.sin(e)
    a[:, site] = np.array([[u, -v], [v, u]]) @ a[:, site]
    return z


def diff(q, v):
    return float(np.sqrt(sum(np.sum((a - b) ** 2) for a, b in zip(q, v, strict=True))))


def observe(q, j, d):
    p = (q[3] ** 2 + q[4] ** 2).sum(0)
    l = j <= d / 2
    a = np.argmax(p * l)
    b = np.argmax(p * ~l)
    m = abs(j - d / 2) <= 2
    escape = (j < -16) | (j > d + 16)
    return [
        float(p.sum()),
        int(j[a]),
        int(j[b]),
        float(p[l].sum()),
        float(p[m].sum()),
        float(p[escape].sum()),
        float(p[a]),
        float(p[b]),
    ]


def trial(d, t, end=1792, reverse=False, native=None, side=0):
    n = end + 256
    j = np.arange(n) - n // 2
    q = mix(n, d, t)
    if reverse:
        q = reflect(q)
    v = kick(q, n // 2 + (-1 if reverse else 1) * side, 1e-6)
    scale = diff(q, v)
    require(scale > 1e-10, "kick")
    hist = []
    initial = q
    guard = 2.0
    worst = 0.0
    for k in range(end + 1):
        if native and k in (0, end - 16):
            sl = slice(n // 2 - 128, n // 2 + 128)
            check = materialize(q)[sl].copy()
            start = k
        if native and 0 < k - start <= 16:
            check = native.step(check.ravel()).reshape(check.shape)
            worst = max(
                worst, float(abs(materialize(q)[sl][16:-16] - check[16:-16]).max())
            )
        if k % 16 == 0:
            hist.append(
                [
                    k,
                    *observe(q, -j if reverse else j, d),
                    diff(q, v) / scale,
                    diff(q, initial),
                ]
            )
        if k == 0:
            total = hist[0][1]
        for state in (q, v):
            guard = min(
                guard,
                1.19 - max(abs(state[3]).max(), abs(state[4]).max()),
                min(state[0].min(), state[1].min()) - 0.01,
            )
            if guard <= 0:
                return {"d": d, "t": t, "failed": k, "history": hist}
        q = step(q)
        v = step(v)
    require(worst < 1e-11 and abs(total - hist[-1][1]) < 1e-9, "native / norm")
    return {
        "d": d,
        "t": t,
        "history": hist,
        "native_error": worst,
        "guard": float(guard),
        "reverse": reverse,
        "side": side,
    }


def run():
    _, st = rule(256, "base")
    rows = []
    for d in (0, 6, 9, 12, 15, 18, 24, 32, 48):
        for t in (0,) if not d else (0, 2, 4, 6, 8, 12, 1, 5):
            r = trial(d, t, native=st if d in (9, 18) else None)
            rows.append(r)
            print(d, t, r.get("failed"), r["history"][-1], flush=True)
        write("pair_clocks", {"rows": rows})


if __name__ == "__main__":
    run()
