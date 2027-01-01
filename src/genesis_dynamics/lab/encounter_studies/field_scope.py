"""Critical scalar comparator. Separate stationary tails, cold reach and transient bounds."""

from fractions import Fraction as F
from hashlib import sha256

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE
from .sign_gate import OUT, require

PIN = "c23bff18c0073a62ec300f4584340f5992441b1290809e7097c6c8bbaf5bf62f"
RULE = (
    "critical scalar u'=[(q+Pu)/(1+q+Pu)−τ]₊ with nonnegative loads on infinite lattice"
)
FIXED = "fixed bounded compact nonnegative nonzero source, symmetric finite probability stencil generating lattice"
AXIAL = "axial nearest-neighbor mean"


def claims():
    yield (
        "tail",
        FIXED + ", τ=0",
        "stationary asymptotic in inverse covariance radius r",
        "(4−d)/r² below four, 1/(r² log r) at four, A(q)r^(2−d) above with positive strictly subadditive amplitude",
        "signed source",
    )
    yield (
        "contrast",
        AXIAL + ", d=3, τ=0, two distinct ordered nonzero compact sources",
        "stationary difference at ordinary radius R",
        "Θ(R^(−(1+√17)/2))",
        "one source zero",
    )
    yield (
        "rhythm",
        AXIAL
        + ", d≤4, τ=0, complete bounded nonnegative history, input in fixed box, one spacetime parity with uniformly positive output there in every L ticks",
        "leading tail on illuminated parity",
        "same as stationary source uniformly in time",
        "recurrence with vanishing amplitude",
    )
    yield (
        "range",
        FIXED + ", τ↓0",
        "greatest stationary positive ordinary radius",
        "Θ(τ^−1/4), Θ((τ log(1/τ))^−1/4), Θ(τ^−1/d) below, at and above d=4",
        "source support depending on τ",
    )
    plane = (
        AXIAL
        + ", cold source-free half-space with prescribed depth-zero plane held at fixed 0<b≤1"
    )
    yield (
        "plane",
        plane + ", 0<τ<1",
        "ever positive depth N",
        "exactly when reverse depth a_N exists and a_N<b",
        "equality a_N=b counted positive",
    )
    yield (
        "limit",
        plane + ", τ↓0",
        "√d τ^1/4 times last positive depth",
        "tends to integral from 0 to ∞ of dy/(2√(y+y³/3))",
        "fixed point source in d≥2",
    )
    yield (
        "cold",
        plane + ", τ=2^−20 and b=1 or 1−τ",
        "last positive depth and first tick there in d=1,2,3",
        "(75,1445), (53,1371), (43,1182)",
        "single boundary pulse",
    )
    yield (
        "point",
        AXIAL + ", cold d=1, τ=2^−20, maintained origin q=1.522232/2",
        "outermost positive site by distance",
        "74 first active at 1291 and 75 always silent",
        "plane held at one",
    )
    yield (
        "travel",
        AXIAL
        + ", τ≥0, identical initial exterior, source-free half-space, boundary discrepancy ≤B",
        "absolute scalar discrepancy at depth n and tick t>0",
        "≤B exp(−n²/(2t)), sharpened to B(2d)^−n at t=n",
        "active interior amplifier",
    )


def verify():
    doc = pinned(ROOT / "work/geodesic_correspondence/tailfield/audit.json", PIN)
    pins = doc["pins"]
    raw = pinned(OUT / "planar_depth.json", pins["engine/planar_depth.json"])
    require(
        sha256((OUT / "planar_depth.py").read_bytes()).hexdigest()
        == pins["engine/planar_depth.py"],
        "depth replay",
    )
    scale, unit = raw["scale"], doc["unit"]
    require(
        (scale, unit) == (2**96, 2**112) and raw["tau"] * 2**20 == scale,
        "directed units",
    )

    def encloses(coarse, fine):
        a, b = coarse
        x, y = fine
        return a * unit <= x * scale <= y * scale <= b * unit

    for d, (test, row, n, tick) in enumerate(
        zip(
            doc["canonical"], raw["rows"], (75, 53, 43), (1445, 1371, 1182), strict=True
        ),
        1,
    ):
        require(
            test["d"] == row["d"] == d
            and test["last"] == row["depth"] == n
            and test["exponent"] == 20,
            "layer index",
        )
        require(
            row["a"][n][1] < scale - raw["tau"] and row["a"][n + 1][0] > scale,
            "strict crossing",
        )
        for a, b in zip(row["a"][-2:], test["edges"], strict=True):
            require(encloses(a, b), "reverse bracket")
        for trial, (low, high), cap in zip(
            reversed(row["forward"]),
            test["cold"],
            (scale, scale - raw["tau"]),
            strict=True,
        ):
            require(
                trial["boundary"] == cap
                and trial["tick"] == low[0] == high[0] == tick
                and 0 < low[1] <= high[1]
                and encloses(trial["phi"], (low[1], high[1])),
                "cold first activation",
            )
    point = doc["point"]
    lo, hi = point["required"]
    require(
        lo[1] < F("1.522232") * unit < hi[0]
        and all(t == 1291 and v > 0 and edge == 0 for t, v, _, edge in point["at_74"]),
        "point threshold",
    )
    return doc


def register(add, hashes):
    doc = verify()
    hashes["tailfield"] = PIN
    for name, prep, obs, claim, _ in claims():
        add(
            "tailfield",
            RULE,
            prep,
            obs,
            "specified comparator regime",
            claim,
            True,
            {
                "pins": doc["pins"],
                "scope": "Analytic comparator with finite arithmetic checks. No autonomous boundary, native wiring or empirical field identification.",
            },
            grade=GRADE,
            fact_id="field_" + name,
        )


def review(check):
    rows = {}
    for name, prep, obs, claim, bad in claims():
        for prefix, setup in (("field_", prep), ("wrong_field_", bad)):
            rows[prefix + name] = check(RULE, claim, obs=obs, prep=setup, grade=GRADE)
    return rows
