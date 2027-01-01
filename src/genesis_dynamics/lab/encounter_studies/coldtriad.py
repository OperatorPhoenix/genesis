"""Blank triangles and two single-coordinate arms on the unmodified 881 wire."""

from fractions import Fraction as F
from itertools import product

import numpy as np

from .triad_chain import TAU, C, O, build
from .triggerport import P, contrast, law, require, write


def scalar(self_edges):
    rows = [
        [(1 if i == j else -1, 1, (j,)) for j in range(3) if i != j or self_edges]
        for i in range(3)
    ] + [[]]
    rows[0].append((1, 1, (3,)))
    csr = law.compile_incoming_to_csr(4, rows)
    require(
        law.ConstraintAuditor.audit(csr, strict=True)["passed"], "triangle comparator"
    )
    return law.FastCSRStepperF64(csr)


def floor_path(h):
    grid = 1 << 224
    r = max(F(), h / (C + h) - TAU)
    bounds = [float(r)]
    for _ in range(74):
        r = F((max(F(), 2 * r / (C + 2 * r) - 2 * TAU) * grid) // 1, grid)
        bounds.append(float(r))
    return bounds


def run(g, initial, step, local, cut, eps, s, t):
    raw = initial.copy()
    for z, label, k in [(1, (5, 6), s), (-1, (4, 6), t)]:
        i = g.banks[0] + 2 * P.index(label)
        raw[0, 0, z, i : i + 2] += k * eps / np.sqrt(2) * np.array([1, -1])
    inc = -(s + t) * eps / (8 * np.sqrt(2))
    a2 = F(str(eps)) ** 2 * (s + t) ** 2 / 128
    h = max(F(), 16 * a2 / (C + 32 * F(6, 55) ** 2) - TAU)
    floor = floor_path(h)
    hist = []
    hits = []
    x, y, blank = np.zeros((3, 4))
    for n in range(81):
        if n:
            raw = step.step(raw.ravel()).reshape(raw.shape)
            x, y, blank = local.step(x), cut.step(y), local.step(blank)
        cell = raw[O]
        hs = raw[..., g.h : g.h + 6]
        hits.extend([[n, *idx, hs[tuple(idx)]] for idx in np.argwhere(hs > 0)])
        x[3] = y[3] = cell[g.h]
        if n == 4:
            actual = contrast(cell, g.gated[4], 12)[0]
        hist.append(
            {
                "n": n,
                "h": x[3],
                "xyz": cell[-3:].tolist(),
                "r": cell[-3] - cell[-2],
                "no_self": y[:3].tolist(),
                "disconnected": blank[:3].tolist(),
                "error": max(abs(cell[-3:] - x[:3])),
            }
        )
    print(eps, s, t, hist[5]["h"], hist[6]["r"], hist[-1]["r"], len(hits), flush=True)
    return {
        "eps": eps,
        "signs": [s, t],
        "stock": eps**2 * (s * s + t * t) / 2,
        "expected": inc,
        "a4": actual,
        "h5_exact": str(h),
        "floor_from6": floor,
        "hits": hits,
        "history": hist,
    }


def main():
    g, initial, step, info = build()
    local, cut = scalar(True), scalar(False)
    runs = []
    for eps in (0.008, 0.009):
        for s, t in [*product((1, -1), repeat=2), (1, 0), (-1, 0), (0, 1), (0, -1)]:
            runs.append(run(g, initial, step, local, cut, eps, s, t))
    runs.append(run(g, initial, step, local, cut, 0.0, 0, 0))
    write(
        "coldtriad",
        dict(
            **info,
            runs=runs,
            scope="Uninterrupted native t0..80, all triangles initially zero. Single arms retain per-arm scale. No-self and disconnected scalar comparators use recorded local h or zero; no feedback to fields. Directed 224-bit downward bound starts with exact rational h5.",
        ),
    )


if __name__ == "__main__":
    main()
