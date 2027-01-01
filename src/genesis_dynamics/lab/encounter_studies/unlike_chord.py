"""Finite differences on saved trajectories, tagging paths by visits to core wave coordinates.

The midpoint product and quotient identities are exact over reals. Tags depend on
the factorization and core masks. They are neither powers nor alternative histories.
"""

import json

import numpy as np

from .unlike_pair import OUT, require


def push(a, b, d):
    # a,b are endpoints. Each row of d is one path contribution to b-a.
    r, s, h, x, y, p, q = (a + b) / 2
    dr, ds, dh, dx, dy, dp, dq = d.transpose(1, 0, 2)
    ra, sa, ha, xa, ya, _, _ = a
    rb, sb, hb, xb, yb, _, _ = b
    C = 16 / 11
    tau = 2**-20

    def left(z):
        return np.roll(z, 1, -1)

    def right(z):
        return np.roll(z, -1, -1)

    def near(z):
        return left(z) + right(z)

    def ratio(n0, n1, d0, d1, dn, dd):
        return (2 * dn - (n0 / d0 + n1 / d1) * dd) / (d0 + d1)

    def product(z):
        return left(z) * right(z)

    def cross(z, dz):
        return left(z) * right(dz) + right(z) * left(dz)

    ua, ub, u = [1.2 * z - tau for z in (ra, rb, r)]
    va, vb, v = [1.2 * z - tau for z in (sa, sb, s)]
    S = ratio(
        40 * product(ra),
        40 * product(rb),
        C + 152 * product(ua),
        C + 152 * product(ub),
        40 * cross(r, dr),
        152 * cross(u, 1.2 * dr),
    )
    A, B = 1 + ha**2, 1 + hb**2
    f = (A + B) / 2
    F = 50 * f + 40 * h
    R = ratio(
        10 * sa * A,
        10 * sb * B,
        C + va * (50 * A + 40 * ha),
        C + vb * (50 * B + 40 * hb),
        10 * (f * ds + s * 2 * h * dh),
        F * 1.2 * ds + v * (100 * h + 40) * dh,
    )
    i0, i1 = xa**2 + ya**2, xb**2 + yb**2
    n0, n1 = near(ha) + 16 * ra**2 * i0, near(hb) + 16 * rb**2 * i1
    d0, d1 = C + near(ha) + 32 * ua**2, C + near(hb) + 32 * ub**2
    dn = near(dh) + 16 * ((i0 + i1) * r * dr + (ra**2 + rb**2) * (x * dx + y * dy))
    H = ratio(n0, n1, d0, d1, dn, near(dh) + 64 * u * 1.2 * dr)
    lo, hi = np.sort([n0 / d0 - tau, n1 / d1 - tau], axis=0)
    gate = np.divide(np.maximum(hi, 0), hi - lo, out=np.zeros_like(hi), where=lo < hi)
    H *= np.where(lo >= 0, 1, gate)
    # Complex representation of negative Cayley turn.
    ta, tb = (1 - 1j * ha) / (1 + 1j * ha), (1 - 1j * hb) / (1 + 1j * hb)
    z = (ta + tb) / 2 * (dp + 1j * dq) - 2j * dh * (p + 1j * q) / (
        (1 + 1j * ha) * (1 + 1j * hb)
    )
    return np.stack(
        (
            R,
            S,
            H,
            z.real,
            z.imag,
            0.6 * left(dx) - 0.8 * right(dy),
            0.8 * left(dx) + 0.6 * right(dy),
        ),
        axis=1,
    )


def window(i, t):
    return slice(3 + 2 * ((i + t) % 2), 5 + 2 * ((i + t) % 2)), slice(
        124 + 18 * i, 133 + 18 * i
    )


def measure(base, alt, i):
    d = np.zeros((3, 7, 256))
    d[0] = alt[0] - base[0]
    scale = np.linalg.norm(d)
    error = 0.0
    logs = []
    for t in range(201):
        if t:
            d = push(base[t - 1], alt[t - 1], d)
        for k in (0, 1):
            w, j = window(1 - i if k == 0 else i, t)
            d[k + 1, w, j] += d[k, w, j]
            d[k, w, j] = 0
        # Union of backward cones of the two masks intersected with edit reach.
        radius = min(t, 200 - t)
        sl = slice(124 - radius, 151 + radius)
        error = max(
            error, float(abs(d.sum(0)[:, sl] - (alt[t] - base[t])[:, sl]).max())
        )
        w, j = window(i, t)
        v, l = window(1 - i, t)
        total = (alt[t] - base[t])[w, j]
        ret = d[2, w, j]
        logs.append(
            [
                np.linalg.norm((alt[t] - base[t])[v, l]) / scale,
                np.linalg.norm(total) / scale,
                np.linalg.norm(ret) / scale,
                np.vdot(ret, total) / scale**2,
                np.linalg.norm(d[0, w, j]) / scale,
            ]
        )
    require(error < 1e-12, "chord residual")
    a = np.array(logs)
    return a, {
        "error": error,
        "first_above_1e-10": [
            int(ix[0] + 1024) if len(ix := np.flatnonzero(a[:, j] > 1e-10)) else None
            for j in (0, 2)
        ],
        "peak": a.max(0).tolist(),
        "last": a[-1].tolist(),
    }


def inventory():
    rows = json.loads((OUT / "cold_screen.json").read_text())["rows"]
    unique = {json.dumps([q["x"], q["y"]]): i for i, q in enumerate(rows)}
    result = {}
    for cap in (1.1, 1.4399, 10):
        ids = [i for i in unique.values() if max(rows[i]["negative"]["classes"]) <= cap]
        obs = {}
        for mode in ("negative", "positive", "free"):
            obs[mode] = {
                "fixed_hits": [
                    i
                    for i in ids
                    if rows[i][mode]["guard"] < 0 and rows[i][mode]["late"] >= 0.5
                ],
                "invalid": [i for i in ids if rows[i][mode]["guard"] >= 0],
            }
        result[str(cap)] = {"count": len(ids), "modes": obs}
    return result


def run():
    base = np.load(OUT / "follow_base.npz")["states"][1024:1225]
    logs = {}
    doc = {
        "cold": inventory(),
        "columns": ["partner", "edited", "via_partner", "dot", "bypass"],
    }
    for i in (0, 1):
        for sign in (-1, 1):
            tag = f"{i}_{sign}"
            alt = np.load(OUT / f"lag_pair{tag}.npz")["states"][:201]
            logs[tag], doc[tag] = measure(base, alt, i)
            print(tag, doc[tag])
    np.savez(OUT / "unlike_chord.npz", **logs)
    (OUT / "unlike_chord.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
