"""Exact sign census on stored dyadics via independent spatial parity sums."""

from fractions import Fraction as F

import numpy as np

from .fabric_freeze import ROOT, pinned
from .gap_mode import expected, require, rule, source, wave, write


def census(frame):
    n = len(frame)
    _r, h, x, y = [list(map(F, a)) for a in frame.T]
    norm = sum(q * q for q in x + y)
    require(n == 128 and 0 < norm < F(205, 100) and min(h) >= 0, "seed")
    peaks = []
    for t in range(7):
        m = t // 2

        def cap(j, h=h, m=m, t=t):
            s = h[j - 1] + h[(j + 1) % n]
            p = (
                0
                if t % 2
                else (
                    x[j] ** 2 + y[j] ** 2
                    if m == 0
                    else sum(
                        x[k % n] ** 2 + y[(k + 2) % n] ** 2
                        for k in range(j - m, j + m, 2)
                    )
                )
            )
            b = max(
                (s + 16 * w * w * p) / (F(16, 11) + s + 32 * (F(1199, 1000) * w) ** 2)
                for w in [F(1, 10), F(3, 20)]
            )
            return F(-((-b * 10**14) // 1), 10**14)

        h = list(map(cap, range(n)))
        if t % 2 == 0:
            peaks.append(max(h))
    tan = F(0)
    for a in peaks:
        require(tan * a < 1, "angle")
        tan = (tan + a) / (1 - tan * a)
    threshold = tan * tan / (1 + tan * tan)
    scale = max(q.denominator for q in x + y)

    def block(parity):
        sites = list(range(56 + parity, 73, 2))
        for mask in range(1 << len(sites)):
            v = 0
            for channel in (x, y):
                a = [int(q * scale) for q in channel[parity::2]]
                for k, j in enumerate(sites):
                    if (mask >> k) & 1:
                        a[j // 2] *= -1
                v += sum(
                    (32 * q - 9 * (a[i - 1] + a[(i + 1) % len(a)])) ** 2
                    for i, q in enumerate(a)
                )
            yield (
                v,
                mask.bit_count(),
                [j - 64 for k, j in enumerate(sites) if mask >> k & 1],
            )

    den = int(2500 * norm * scale**2)
    limit = int(den * threshold)
    cuts = [0] * 18
    single = []
    odd = list(block(1))
    for a, i, u in block(0):
        for b, j, v in odd:
            if a + b > limit:
                cuts[i + j] += 1
                if i + j == 1:
                    single.extend(u + v)
    receipt = pinned(
        ROOT / "work/geodesic_correspondence/launchfloor/audit.json",
        "0a4eb4254c823070784cf94bd7000c63312e3283532dbc31ecc8253a40a795de",
    )
    ref = receipt["signs"]
    require(
        peaks == list(map(F, receipt["proof"][0]["peak_bounds"]))
        and threshold == F(ref["sin2"])
        and cuts == ref["cuts"]
        and sorted(single) == ref["single"],
        "exact census",
    )
    return {
        "total": 2**17,
        "cuts": cuts,
        "excluded": sum(cuts),
        "single": sorted(single),
    }


def controls(seed):
    _, st = rule(128, "base")
    rows = {}
    for kind in ("original", "scale", "tiny", "turn"):
        q = expected(seed, 0)
        mean = q[:, 0:2].mean(1)
        if kind == "scale":
            q[:, 4:8] = mean[:, None] + (1 + 1e-9) * (q[:, 4:8] - mean[:, None])
        if kind == "tiny":
            a, b = q[64, [4, 6]] - mean[64]
            s, c = np.sin(1e-9), np.cos(1e-9)
            u, v = c * a - s * b, s * a + c * b
            q[64, 4:8] = mean[64] + np.array([u, -u, v, -v])
        if kind == "turn":
            q[64, 4:8] = q[64, [5, 4, 7, 6]]
        z = wave(q[:, :8])
        for _ in range(16):
            q = st.step(q.ravel()).reshape(q.shape)
            require(q[:, :22].min() > 0, "active")
        rows[kind] = {
            "budgets": (z.reshape(2, -1, 2) ** 2).sum((0, 1)).tolist(),
            "residual": float(abs(wave(q[:, :8]) - z).max()),
        }
    return rows


if __name__ == "__main__":
    seed = source()
    result = {"census": census(seed[0]), "native": controls(seed)}
    write("turn_masks", result)
    print(result)
