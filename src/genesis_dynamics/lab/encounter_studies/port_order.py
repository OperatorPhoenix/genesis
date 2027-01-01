"""Two quiet square starts. Open nonlinear sections, native final-section cone."""

from itertools import product

import numpy as np

from .contender import H, circuit, init
from .detector_arms import DIRS, EDGES, RHO, SITES, norm2, turn, walk
from .triggerport import SH, P, V, contrast, require, write

POINTS = SITES + [(x, y, 2) for x, y, z in SITES]
LABELS = DIRS * 2


def patch(g, step, z, p):
    # Distinct moving labels => no axis can move more than one.
    require(all(np.max(np.abs(V[i] + V[j])) <= 1 for i, j in P), "reach")
    a = np.zeros((*SH, 29))
    mask = np.full(SH, 6)
    for x in product(range(-1, 3), range(-1, 3), range(-1, 4)):
        if x in z:
            a[x][:28] = z[x]
    for x, d, r in zip(POINTS, LABELS, p, strict=True):
        a[x][28] = r
        mask[x] = d
    X = H * np.broadcast_to((mask[..., None] == np.arange(7))[..., None], (*SH, 7, 8))
    raw = init(g, X, a)
    out = {}
    for t in range(51, 61):
        raw = step.step(raw.ravel()).reshape(raw.shape)
        if t == 54:
            out["a"] = [
                contrast(raw[x], g.gated[4], 12)[2 * d]
                for x, d in zip(POINTS, LABELS, strict=True)
            ]
        if t == 55:
            out["h"] = [raw[x][g.h + d] for x, d in zip(POINTS, LABELS, strict=True)]
    out["zp"] = [contrast(raw[x], g.banks[0], 29).tolist() for x in POINTS]
    return out


def trial(g, step, amp, left, right):
    p = np.array([left, 0, right, 0, 0, 0, 0, 0]) * amp
    z = {}
    hist = []
    for n in range(6):
        if n == 5:
            raw = patch(g, step, z, p)
        z = walk(z) if z else {}
        for x in POINTS:
            z.setdefault(x, np.zeros(28))
        a = np.array([z[x] @ EDGES[d] for x, d in zip(POINTS, LABELS, strict=True)])
        h, c, s, _ = turn(a)
        j = c * p + (s - 1) * a
        p = s * p - c * a
        for x, d, r in zip(POINTS, LABELS, j, strict=True):
            z[x] = z[x] + r * EDGES[d]
        hist.append(
            {
                "t": 10 * n + 5,
                "a": a.tolist(),
                "margin": (abs(a) - RHO).tolist(),
                "h": h.tolist(),
                "j": j.tolist(),
                "p_after": p.tolist(),
                "B": p[:4] @ p[:4],
                "C": p[4:] @ p[4:],
                "wave": norm2(z),
                "total": p @ p + norm2(z),
            }
        )
    err = max(
        np.max(abs(raw["a"] - a)),
        np.max(abs(raw["h"] - h)),
        np.max(abs(np.array(raw["zp"]) - np.column_stack(([z[x] for x in POINTS], p)))),
    )
    C = [[r["t"], i] for r in hist for i, v in enumerate(r["h"][4:]) if v > 0]
    print(amp, left, right, C, h[4:], a[4:], err, flush=True)
    return {
        "amp": amp,
        "signs": [left, right],
        "initial": 2 * amp**2,
        "history": hist,
        "C_fires": C,
        "native": raw,
        "error": err,
    }


def main():
    g = circuit()
    step, data = g.compile()
    runs = [
        trial(g, step, a, l, r)
        for a in (0.006, 0.0065, 0.007)
        for l, r in product((1, -1), repeat=2)
    ]
    write(
        "port_order",
        dict(
            **data,
            rho=RHO,
            points=POINTS,
            labels=LABELS,
            runs=runs,
            scope="Open binary64 reduced sections 0..60. Native resolved 5-cube initialized at 50 from reduced open wave on [-1,2]^2 x [-1,3]. Only eight corner outputs through 60 scored. This patch tests the last section, not an uninterrupted raw trajectory. B,C stored port norms squared at section end.",
        ),
    )


if __name__ == "__main__":
    main()
