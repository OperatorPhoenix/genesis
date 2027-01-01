"""Exact D4 interpolation and a finite unitary ten-rail control."""

import hashlib
import json
from fractions import Fraction as F
from itertools import product

from mpmath import mp

from .fabric_freeze import ROOT
from .sign_gate import OUT, require


def det(a, b, c):
    return sum(a[j] * (b[j - 2] * c[j - 1] - c[j - 2] * b[j - 1]) for j in range(3))


def orbit(x, y):
    return sorted(
        {
            (s * a, t * b)
            for a, b in ((x, y), (y, x))
            for s, t in product((-1, 1), repeat=2)
        }
    )


def trial(L):
    c, s = F(L**2 - 1, L**2 + 1), F(2 * L, L**2 + 1)
    ph = [(F(1), F(0))]
    for _ in range(25):
        x, y = ph[-1]
        ph.append((x * c - y * s, x * s + y * c))
    rings = [orbit(*r) for r in ((25, 0), (24, 7), (20, 15))]
    require(len(set().union(*rings)) == 20, "orbit sizes")

    def moment(ring, i, j):
        re = im = 0
        for a, b in ring:
            x, y = ph[abs(i * a)]
            u, v = ph[abs(j * b)]
            if i * a < 0:
                y = -y
            if j * b < 0:
                v = -v
            re += x * u - y * v
            im += x * v + y * u
        require(im == 0, "symmetry")
        return re / len(ring)

    rows = [
        [moment(ring, *freq) for freq in ((0, 0), (1, 0), (1, 1))] for ring in rings
    ]
    d = det(*rows)
    weights = [
        det(*(r if k != j else (1, 1, 1) for k, r in enumerate(rows))) / d
        for j in range(3)
    ]
    for i, j in product((-1, 0, 1), repeat=2):
        require(
            sum(w * moment(ring, i, j) for w, ring in zip(weights, rings, strict=True))
            == 1,
            "nine modes",
        )
    price = sum(map(abs, weights))
    # S swaps four moving pairs with opposite phases and has stationary signs + and −.
    # e² per rail = 1/8 axial, 1/32 diagonal, 3/16 stationary.
    # U=S(2ee*−I) gives det(y−U)=(y²−1)^4 (y²−2 f y+1).
    values = [(4 * r[1] + r[2]) / 8 for r in rows]
    target = values[0]
    center = F(5, 8)
    gap = center - target
    residuals = [target - v for v in values]
    require(
        sum(w * g for w, g in zip(weights, residuals, strict=True)) == -gap,
        "axis target",
    )
    det0 = 2 * gap * (4 * (1 - target**2)) ** 4
    floor = det0 / (512 * price)
    require(max(map(abs, residuals)) >= gap / price >= floor > 0, "unitary price")

    def real(x):
        return mp.mpf(x.numerator) / x.denominator

    def fmt(x):
        return mp.nstr(x, 28)

    t = 2 * mp.atan(mp.mpf(1) / L)
    diag = mp.cos(25 * t / mp.sqrt(2))
    chords = [
        2 * mp.sin(abs(mp.acos(real(v)) - mp.acos(real(target))) / 2) for v in values
    ]
    delta = real(target) - (4 * diag + diag**2) / 8
    print(
        L,
        float(price),
        [float(x) for x in weights],
        float(floor),
        [float(x) for x in residuals],
        float(delta),
        float(delta / (25 * t) ** 6),
    )
    return {
        "L": L,
        "weights": list(map(str, weights)),
        "K": str(price),
        "det_half_axis_basis": str(d),
        "cosines": list(map(str, values)),
        "axis_minus_orbits": list(map(str, residuals)),
        "scalar_floor": str(gap / price),
        "ten_rail_floor": str(floor),
        "chords": list(map(fmt, chords)),
        "axis_minus_diagonal": fmt(delta),
        "sixth_scaled": fmt(delta / (25 * t) ** 6),
    }


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/framephase/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "f5800cbe0e07c6cdc89011b5618ba3097b25dad745da5e21d757d67dae175ae5",
        "plan",
    )
    with mp.workdps(70):
        doc = {"plan": pin, "rows": [trial(L) for L in (20, 200)]}
    (OUT / "frame_price.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
