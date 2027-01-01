"""Finite-shift square field with a compact spectator, tested on native settled layouts."""

from hashlib import sha256

import numpy as np

from .audit import OUT
from .contender import H, circuit, init, peak
from .triggerport import (
    BAR,
    EDGES,
    SH,
    TAU,
    E,
    I,
    J,
    U,
    V,
    contrast,
    exterior,
    require,
    write,
)

SITES = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]
DIRS = [0, 2, 1, 3]


def compact():
    # Sparse vector polynomials, shifts in integer coordinates before periodization.
    o = np.zeros(3, dtype=int)
    labels = np.eye(8)
    e = [(o, E)]
    b = [
        (np.array(x), (labels[d] - labels[6]) / np.sqrt(2))
        for x, d in zip(SITES, DIRS, strict=True)
    ]

    def flip(a):
        return [
            (x + V[i], w[i] * labels[BAR[i]]) for x, w in a for i in np.flatnonzero(w)
        ]

    def u(d):
        return [(o, labels[d]), (V[d], -labels[BAR[d]])]

    coeff = {}

    def wedge(a, b, scale, offsets):
        for x, p in a:
            for y, q in b:
                v = scale * (p[I] * q[J] - p[J] * q[I])
                for off in offsets:
                    key = tuple(x + y + off)
                    coeff[key] = coeff.get(key, 0) + v

    wedge(e, b, 0.5, [o])
    wedge(flip(e), flip(b), -0.5, [o])
    wedge([(o, labels[6])], b + flip(b), np.sqrt(8) / 32, V)
    wedge(u(0), u(2), 1 / 16, V)
    z = np.zeros((*SH, 28))
    for x, v in coeff.items():
        z[x] += v
    source = np.zeros_like(z)
    for x, d in zip(SITES, DIRS, strict=True):
        source[x] = EDGES[d]
    checks = {
        "field_cost": (z * z).sum(),
        "sites": np.count_nonzero((z * z).sum(-1) > 1e-24),
        "entries": np.count_nonzero(abs(z) > 1e-12),
        "residual": peak(z - exterior(z) - source),
        "electric": peak(z @ EDGES.T - source @ EDGES.T / 2),
        "rounding": peak(z * 32 - np.rint(z * 32)),
    }
    print(checks, flush=True)
    require(
        max(checks["electric"], checks["residual"], abs(checks["field_cost"] - 63 / 32))
        < 1e-13,
        "field",
    )
    return z, checks


def main():
    z, checks = compact()
    g = circuit()
    step, data = g.compile()

    def tick(raw):
        return step.step(raw.ravel()).reshape(raw.shape)

    runs = []
    saved = {"z": z}
    layout = np.full(SH, 6)
    for site, d in zip(SITES, DIRS, strict=True):
        layout[site] = d
    square = layout[..., None] == np.arange(6)
    extra = np.random.default_rng(9853).integers(0, 6, SH)
    for label, mask in (
        ("idle", layout),
        ("extra", np.where(layout == 6, extra, layout)),
    ):
        X = np.repeat((mask[..., None] == np.arange(7))[..., None], 8, axis=-1) * H
        saved[label] = mask
        blank = init(g, X, np.zeros((*SH, 29)))
        base = [blank]
        for _ in range(10):
            base.append(tick(base[-1]))
        for j in (0.00072, -0.00072, 0.0005):
            h = max(0, 4 * j * j / (16 / 11 + 32 * U * U) - TAU)
            y = 4 * h / (8 + 16 * h)
            p = j / 2 * (1 + y) / (1 - y)
            zp = np.concatenate((j * z, (p * (layout != 6))[..., None]), axis=-1)
            start = init(g, X, zp)
            raw = start
            full = blank.copy()
            for t in range(10):
                full += raw - base[t]
                raw = tick(raw)
            after = tick(full)
            prefix = label + str(round(j * 1e6))
            saved[prefix + "_full"] = full
            saved[prefix + "_next"] = after
            current = contrast(after, g.gate, 12)[..., ::2]
            obs = after[..., g.h : g.h + 6]
            report = {
                "layout": label,
                "j": j,
                "h": h,
                "p": p,
                "norm": np.linalg.norm(zp),
                "cost": (zp * zp).sum(),
                "current": current[square].tolist(),
                "outside_current": peak(current[~square]),
                "fires": np.count_nonzero(obs > 0),
                "h_error": peak(obs - h * square),
                "current_error": peak(current - j * square),
                "section_error": peak(raw - start),
                "native_error": peak(after - full),
            }
            runs.append(report)
            print(
                label,
                j,
                report["norm"],
                report["fires"],
                report["native_error"],
                flush=True,
            )
    path = OUT / "contender_compact.npz"
    np.savez_compressed(path, **saved)
    write(
        "contender_compact",
        dict(
            **data,
            shape=SH,
            checks=checks,
            seed=9853,
            raw=path.name,
            sha256=sha256(path.read_bytes()).hexdigest(),
            runs=runs,
            scope="Periodic cube. Prepared compact square, idle or all other sites selected independently from six directions. One section per phase plus one tick of simultaneous lift. No stability claim.",
        ),
    )
    for r in runs:
        require(
            max(
                r[k]
                for k in ("h_error", "current_error", "section_error", "native_error")
            )
            < 1e-13
            and r["fires"] == (4 if r["h"] else 0),
            "lift",
        )


if __name__ == "__main__":
    main()
