"""Projected quadratic channels and separate fourth-order continuation test."""

from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .stock_filter import require

PIN = "b920646d677b9793b05e640282ea9f4f688d7034361b2802f7bb5e82b65bfccc"
PREP = "nominal odd-A planes, same spatial parity, quadratic order"
OBS = "free exterior channel allowed"
GRADE = "conditional dispersion"


def folded(v):
    # Eliminate cos²(omega) from v²=(a²-cos²(omega))/(1-cos²(omega)).
    require(0 <= v <= F(3, 5), "group speed")
    r = (F(9, 25) - v * v) / (1 - v * v)
    return 1 - 2 * (1 - 2 * r) ** 2


def verify():
    root = ROOT / "work/geodesic_correspondence"
    doc = pinned(root / "beatspectrum/audit.json", PIN)
    src = pinned(root / "boundport/audit.json", doc["owner"])
    gate = folded(F(0))
    require(gate == F(doc["threshold"]) == F(527, 625), "band edge")
    rows = {(r["parity"], r["line"]): r for r in doc["rows"]}
    require(len(rows) == len(doc["rows"]) == 10, "line census")
    for parity in (0, 1):
        f, s = sorted(
            tuple(F(r["cosine_e9"] + sign * r["error_e9"], 10**9) for sign in (-1, 1))
            for r in src["trials"]
            if r["parity"] == parity
        )
        require(-1 < f[0] < f[1] < s[0] < s[1] < 0, "disjoint phase intervals")
        # Sum angles stay in (π,2π), difference in (0,π). Thus corners
        # suffice. Test each radical by squaring with its sign fixed.
        for x in f:
            for y in s:
                rad = (1 - x * x) * (1 - y * y)
                for name, base, sign in (
                    ("sum", x * y, -1),
                    ("difference", x * y, 1),
                    ("fast twice", 2 * x * x - 1, 0),
                    ("slow twice", 2 * y * y - 1, 0),
                    ("zero", F(1), 0),
                ):
                    row = rows[parity, name]
                    lo, hi = (F(n, doc["scale"]) for n in row["cosine"])
                    if row["travel"]:
                        require(hi < gate, "propagating")
                        v, w = (F(n, doc["scale"]) for n in row["speed"])
                        lo, hi = max(lo, folded(w)), min(hi, folded(v))
                    else:
                        require(lo > gate and "speed" not in row, "closed")
                    if sign:
                        l, u = sorted((sign * (lo - base), sign * (hi - base)))
                        require(
                            lo <= hi and u >= 0 and max(l, 0) ** 2 <= rad <= u * u,
                            "radical enclosure",
                        )
                    else:
                        require(lo <= base <= hi, "double or zero")
    return rows


FOURTH_PIN = "a205a76d78c2b7c238baddd8bee71c001a38864fc739891f4eb20954d2e6057b"
FAST_PREP = "nominal single fast plane, regular one-phase branch, kth harmonic first allowed at order k"
FAST_OBS = "localized expansion through fourth order"


def fast_fourth(checks):
    root = ROOT / "work/geodesic_correspondence/fastline4"
    data = pinned(root / "audit.json", FOURTH_PIN)
    pins = (
        "ea6024f4e78c907cad69592793b94061934568255118f5a6927c83b2a9f8946c",
        "e3537210fdf4c7943bf8f89529832fd9ab928894dbaa84796102368c5034c900",
    )
    gate = folded(F(0))
    for i, (doc, sample, pin) in enumerate(zip(data, checks, pins, strict=True)):
        require(doc["parity"] == sample["parity"] == i, "fast parity")
        c = F(pinned(root / f"trial{i}.json", pin)[0], 2**52)
        low, high = (F(n, 10**8) for n in doc["speed_e8"])
        # On this short interval each Chebyshev polynomial is monotone.
        for x in (c - F(4, 10**12), c + F(4, 10**12)):
            require(-1 < x < F(-98, 100), "fast angle")
            h2 = 2 * x * x - 1
            h3 = 3 * x - 4 * x**3
            h4 = 2 * h2 * h2 - 1
            require(
                min(h2, h3) > gate > folded(low) >= h4 >= folded(high),
                "harmonic channels",
            )
        require(
            all(
                F(doc[k]["defect"]) < F(53, 10000)
                for k in ("second", "third", "fourth")
            ),
            "inverse",
        )
        require(
            max(sample["errors"]) < 1e-13 and sample["rhs_diff"] < 1e-9,
            "analytic controls",
        )
        boxes = {(s, l): tuple(map(F, r)) for s, l, *r in doc["components"]}
        seen = set()
        for s, l, re, im, mod, _ in sample["outputs"]:
            x, y, u, v = boxes[s, l]
            require(x <= re <= y and u <= im <= v, "complex projection")
            distance = max(x, -y, 0) ** 2 + max(u, -v, 0) ** 2
            require(distance > F(22, 10**6) ** 2, "nonzero fourth harmonic")
            seen.add((s, l))
        require(seen == {(-1, 0), (-1, 2), (1, 0), (1, 2)}, "four projections")
    return data
