"""Remote one-site contrasts on a supplied line. The bound concerns a wave difference."""

import itertools
from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE, GUARD, RULE
from .stock_filter import require

PIN = "7e65db5669a37034f2a2ccd894d839a71eb52d2ab001c16a8ab7b7a6d3af86c2"
SIDE = GUARD + ", oriented j, joint stock outside [−K,K] <10⁻⁶"
PAIR = (
    SIDE
    + ", same medium, differ only at one vector J>K+1600 and optionally one opposite vector beyond cutoff, both tail caps hold"
)
BAND = "edited class on its A timing, max of both outward mark limsups < u < v < .6"
CONTRAST = "signed wave difference has strictly positive limiting power in (u,v), individual limits cannot both vanish"
ANGLE = SIDE + ", fixed remaining data, rotate a nonzero vector at J>K+1600"
ONE = "at most one angle modulo 2π"
MINIMUM = SIDE + ", persistent at scalar or Pareto minimum with limiting velocity v"
TRACK = "clears or oriented center separation divided by walk index has limsup ≥.6+|v|"
BOTH = "survival requires upper speed ≥.6 and lower speed ≤−.6"


def verify(doc, root):
    deps = {k: pinned(root / k / "audit.json", v) for k, v in doc["pins"].items()}
    require(F(doc["loss"]) == F(deps["waveinverse"]["lip"]) < F(".64"), "prefix loss")
    require(
        doc["start"] == [344, 345] and doc["threshold"] == 1600 and doc["cone"] == 513,
        "startup",
    )
    for t, margin in zip(doc["start"], doc["minimum_margin"], strict=True):
        require(
            2 * t < doc["threshold"] and t // 2 + 341 <= doc["cone"], "tail truncation"
        )
        # The latest possible read is w+1. Minimum clearance occurs at w=2t.
        require(
            doc["threshold"] + 1 - 3 * t - 2 - doc["cone"] == margin > 0,
            "leading ray clearance",
        )
    require(doc["one_site_cases"] == 2 * (17**2 - 1), "inward controls")
    for row in doc["ranks"]:
        require(
            row["full_rank"] == 2 * row["sites"] == row["possible_delay"] + 1,
            "edge delay",
        )


TYPICAL = "a48cb0fd0e2ae83026bfa1475859d3111dc456b138f740622b70daaa2b1a67fb"
FIXED = GUARD + ", fixed initial medium and exact four powers, at least one positive"
GENERIC = (
    FIXED
    + ", wave ℓ² spheres, fixed site powers with variable angles, or fixed vectors up to site signs"
)
RANDOM = (
    FIXED
    + ", fixed vectors up to sign, conditionally independent sign subsequence with divergent minority sum on each unbounded side of each populated class"
)
JOINT = "each side separately, every 0<c<.6, joint power beyond cn at tick 2n"
SLOW = "outward mark limsup s<.6, every open speed band strictly between s and .6"
POSITIVE = "strictly positive limsup"
BANDS = "positive limiting power in each populated class"
CATEGORY = "outside a meager set"
PROB = "almost surely"


def verify_typical(doc):
    require(doc["pin"] == PIN and doc["biased_controls"] == 1000, "sign law")
    for k, count, size, total in doc["flip_sets"]:
        require(count > 0 and 2 * size == total == 2**k, "finite parity control")
    # Finite parity sets can avoid every adjacent flip without being small.
    require(doc["flip_sets"][-1] == [4, 743, 8, 16], "four-sign control")
    path = doc["path_only"]
    require(len(path) == 9 and path[0] == [1, 1], "kinematic witness")
    for (t, j), (u, k) in itertools.pairwise(path):
        require(
            u > t and abs(k - j) <= u - t and 5 * abs(k) == 3 * u and j * k < 0,
            "separate subsequences",
        )


def typical_claims():
    for name, prep, grade in [("category", GENERIC, CATEGORY), ("signs", RANDOM, PROB)]:
        yield "typical_" + name, prep, JOINT, POSITIVE, grade
        yield "typical_bands_" + name, prep, SLOW, BANDS, grade
    yield "typical_compact", FIXED + ", compact launch", JOINT, POSITIVE, GRADE
    yield (
        "typical_half",
        FIXED + ", selected populated class bounded on tested side",
        SLOW,
        "positive limiting power in that class",
        GRADE,
    )
    yield (
        "typical_min",
        RANDOM + ", scalar or Pareto minimal powers",
        "persistence with limiting center velocity",
        "probability zero",
        PROB,
    )


def claims():
    yield "local_band", PAIR, BAND, CONTRAST
    yield (
        "local_fixed",
        ANGLE,
        "silent edited class on one fixed (u,v) with outward mark limsup < u < v < .6",
        ONE,
    )
    yield (
        "local_any",
        ANGLE,
        "any silent open band above own outward mark limsup and below .6",
        "at most countably many angles",
    )
    yield (
        "local_joint",
        ANGLE,
        "zero limsup of joint power beyond cn for some 0<c<.6",
        ONE,
    )
    yield (
        "local_track",
        MINIMUM,
        "genuine launch rotation at a nonzero site on trailing side beyond cutoff",
        TRACK,
    )
    yield (
        "local_both",
        MINIMUM + ", |v|<.6",
        "genuine launch rotations at two nonzero sites beyond cutoff on opposite sides",
        BOTH,
    )


GAP = "8fb73d6f10306c585a7b69d675515d97ab71349e360eff1db3a1bd01c4053e3e"
WIDTH = "bc48ff3dac0c685d5d9d04e9f6df924c2733a9330b3233f274f5deea800ca7b0"
FIXED = (
    GUARD
    + ", complete integer-time history, uniformly tight about a fixed region, populated A moving class, fixed free wings"
)
WINDOW = (
    FIXED
    + ", [−J,J] contains all nonfree turns and ≥half class power on one frame, W=2J+1"
)
FRAME = "either wing separately, every A frame, amplitude root limsup per site"
ROOTS = (
    "nonempty temporal support S in |cos ω|≥.6, rate max_S (|cos ω|−√(cos²ω−.36))/.6"
)
LOWER = "some distance from πℤ >.001/W, amplitude root limsup >1/3+10⁻⁷/W²"
TAILS = (("gaptrace", FIXED, ROOTS, GAP), ("tailwidth", WINDOW, LOWER, WIDTH))


def verify_wing(g, w):
    a, b, r, u = map(F, g["endpoint"])
    require(
        (a, b) == (F(3, 5), F(4, 5)) and r * u == 1 and r + u == 2 / a and r < u,
        "gap roots",
    )
    require(g["second"] == "b/(lambda-a*z)", "projected port phase")
    # Squared cleared determinant for the k and -k branches, x = cos k.
    for i in range(-99, 100):
        x = F(i, 100)
        require(
            4 * (a * b) ** 2 * (1 - x * x) > 0,
            "branch separation",
        )
    require(w["pins"]["gaptrace"] == GAP and g["aliases"] == "frames 0,1", "frame pair")
    partner, loss, growth, d, inc = map(
        F,
        [
            w[k]
            for k in (
                "partner",
                "loss",
                "growth32",
                "bandwidth_factor",
                "tail_increment",
            )
        ],
    )
    require(
        partner == (F(".99") - a) / b
        and loss == 32 * 11 * d
        and partner - loss > F(".1"),
        "inward cone",
    )
    require(
        growth == F(5, 4) ** 32 > 60
        and d == F(".001")
        and d * d / 3 > F("2.4") * inc
        and inc == F("1e-7"),
        "width price",
    )


PERIOD = "7091b4f398f31da29687c0c123c75966d429ae84c1dd78a73edea5956e42324e"
MOVIE = (
    FIXED
    + ", one timing has exactly q-walk repeating site powers at every site and time"
)
SELECT = "L=lcm(q,2), θ=mπ/L>0 with cos θ>.6, exterior sign after L is (−1)^m. q=1,2 impossible. q=3,4 require π/6,π/4 respectively"


def verify_period(doc):
    require(doc["pins"]["tailwidth"] == WIDTH, "period dependency")
    # Sturm count for the path adjacency matrix at 2a. Principal minors scaled by 5^k.
    minors = [1, 6]
    for _ in range(62):
        minors.append(6 * minors[-1] - 25 * minors[-2])
    expected = []
    for q in range(1, 33):
        length = q if q % 2 == 0 else 2 * q
        count = sum(x * y < 0 for x, y in itertools.pairwise(minors[:length]))
        expected.append({"q": q, "L": length, "m": list(range(1, count + 1))})
    require(doc["selection"] == expected, "period selector")
    require([b[0] for b in doc["bounds"]] == [3, 4], "period bounds")
    for q, lo, hi in doc["bounds"]:
        lower, upper = F(lo), F(hi)
        require(
            0 < lower < upper < 1
            and (F(".3") * (lower + 1 / lower)) ** 2
            > {3: F(3, 4), 4: F(1, 2)}[q]
            > (F(".3") * (upper + 1 / upper)) ** 2,
            "spatial exponent",
        )


LIVE = "f0bd3d39535a28756005ff0fdb352bc77de0716e10f733dd71db24ebdb1f13f9"
MARK = GUARD + ", A power ≥p>0 at anchor"
SHARE = GUARD + ", P>0 at A site j, share P divided by summed A power at j and j±2"
DROP = "same site A power four native ticks later"
LOSS = "strictly smaller"
NEAR = "some four-tick A power change exceeds δ(p)>0 within finite forward time and spatial radius H(p)"
LIVE_ROWS = (
    ("live_near", MARK, "all native ticks and sites", NEAR),
    ("live_drop", SHARE + ">.90", DROP, LOSS),
    ("live_strong", SHARE + "≥.95", DROP, "strictly below .88P"),
    (
        "live_equal",
        GUARD + ", h=0, only x(j)=.3 and y(j+2)=.1 in A, empty B",
        DROP,
        "equals P at share .90",
    ),
)


def verify_live(doc):
    require(doc["pin"] == PERIOD, "period premise")
    a, b = F(".6"), F(".8")
    share, strong, loss = map(
        F, [doc["critical_ratio"], doc["strong_ratio"], doc["strict_loss"]]
    )
    require(
        share == F(".9") and b + a / 3 == 1 and strong == F(".95") and loss == F(".12"),
        "share thresholds",
    )
    q = (1 - strong) / strong
    margin = 1 - loss - b * b - a * a * q
    require(margin > 0 and margin**2 > 4 * a * a * b * b * q, "strict drop")
    rows = [tuple(map(F, row)) for row in doc["return_xy_power"]]
    require(
        rows
        == [(F(".3"), F(i, 30), (b * F(".3") + a * F(i, 30)) ** 2) for i in range(7)]
        and rows[3][2] == rows[3][0] ** 2,
        "return control",
    )


PRICE = "9f828dc2d10f9f35524d20db54e47180d20dd7e0cf1307952a75ee24a0396877"
PRICED = MARK + ", 0<p≤1.1"
APERTURE = "within priced radius, seven A frames every two native ticks, five stride-four comparisons"
BOUND = "some absolute change >δ(p) within 12 ticks"
START = "anchor every four ticks through 160, then " + APERTURE
DEADLINE = "some absolute change >δ(p) within 172 ticks"
VARIATION = (
    ("variation_warm", PRICED + ", t≥158", APERTURE, BOUND),
    ("variation_start", PRICED, START, DEADLINE),
)


def variation_price(p):
    require(
        isinstance(p, (int, F)) and not isinstance(p, bool) and 0 < p <= F("1.1"),
        "rational mark",
    )
    p = F(p)
    H = 330**2
    m = -(-16 * H // p)
    B = p / (100000 * H * m)
    L = -(-6 // B)
    delta = B / (2 * L)
    require(
        40 * delta < p / 100
        and F("2.2") / L + L * delta < B
        and (F(".4") * p - 450 * m * H * B) / H > F(".3") * p / H > 10000 * B
        and m * F(".3") * p / H > F("2.2"),
        "variation bill",
    )
    return {
        "p": str(p),
        "m": m,
        "B": str(B),
        "radius": m + 2 * L + 6,
        "delta": str(delta),
    }


def verify_price(doc):
    require(
        doc["pin"] == LIVE
        and doc["warm"] == 158
        and doc["last_tick"] == 172
        and F(doc["parity"]) == F("1.4"),
        "variation premise",
    )
    require(
        doc["prices"]
        == [variation_price(F(p)) for p in ("1.1", ".01", "1e-6", "1e-8")],
        "variation size",
    )
    require(F(".34") * F(".89") ** 110 < F(1, 2**20), "startup floor")
    for h, d, e, p, f in [(1, ".16", ".16", 0, ".89"), ("1.4", ".17", ".13", "1.1", 1)]:
        h, d, e, p, f = map(F, (h, d, e, p, f))
        require(
            850 * h + 244 * d + 145 * p <= 1000 * f * h
            and h + 2 * e <= 10 * f * d
            and 728 * d <= 1000 * f * e,
            "parity envelope",
        )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    g, w = [pinned(root / name / "audit.json", pin) for name, _, _, pin in TAILS]
    verify_wing(g, w)
    period = pinned(root / "wingperiod/audit.json", PERIOD)
    verify_period(period)
    hashes["wingperiod"] = PERIOD
    live = pinned(root / "livechange/audit.json", LIVE)
    verify_live(live)
    hashes["livechange"] = LIVE
    price = pinned(root / "variationprice/audit.json", PRICE)
    verify_price(price)
    hashes["variationprice"] = PRICE
    for name, p, o, k in VARIATION:
        add(
            "variationprice",
            RULE,
            p,
            o,
            "native ticks",
            k,
            True,
            dict(
                price,
                limit="Sufficient aperture only. No resolution, recurrence, exchange or binding inferred.",
            ),
            grade=GRADE,
            fact_id=name,
        )
    for name, p, o, k in LIVE_ROWS:
        add(
            "livechange",
            RULE,
            p,
            o,
            "four native ticks per comparison",
            k,
            True,
            dict(
                live,
                limit="No computed general neighborhood or margin. A single return allows equality at .90. Motion alone may produce the variation.",
            ),
            grade=GRADE,
            fact_id=name,
        )
    add(
        "wingperiod",
        RULE,
        MOVIE,
        FRAME,
        "complete walks",
        SELECT,
        True,
        dict(
            period,
            limit="Necessary per populated class and side. No existence or hidden period inference.",
        ),
        grade=GRADE,
        fact_id="wingperiod",
    )
    pinned(root / "movingfront/audit.json", g["pin"])
    pinned(root / "groundmotion/audit.json", w["pins"]["groundmotion"])
    for (name, p, k, pin), doc in zip(TAILS, (g, w)):
        hashes[name] = pin
        add(
            name,
            RULE,
            p,
            FRAME,
            "complete walks",
            k,
            True,
            dict(
                doc,
                limit="Conditional analytic result. Arithmetic checks only. No finite detector floor, period or pointwise lower bound.",
            ),
            grade=GRADE,
            fact_id=name,
        )

    root = ROOT / "work/geodesic_correspondence"
    doc = pinned(root / "localfront/audit.json", PIN)
    verify(doc, root)
    hashes["localfront"] = PIN
    typical = pinned(root / "typicalfront/audit.json", TYPICAL)
    verify_typical(typical)
    hashes["typicalfront"] = TYPICAL
    for name, p, o, k, grade in typical_claims():
        add(
            "typicalfront",
            RULE,
            p,
            o,
            "asymptotic walks",
            k,
            True,
            dict(
                typical,
                limit="Preparation law supplied. Sides may use different subsequences. No unconditional clearing or persistent object inferred.",
            ),
            grade=grade,
            fact_id=name,
        )
    for name, p, o, k in claims():
        add(
            "localfront",
            RULE,
            p,
            o,
            "asymptotic walks",
            k,
            True,
            dict(
                doc,
                limit="No uniform signal size, disruption deadline, object identity or net export inferred. Two-sided survival is conditional.",
            ),
            grade=GRADE,
            fact_id=name,
        )


def review(check):
    out = {
        name: check(RULE, k, prep=p, obs=o, grade=GRADE) for name, p, o, k in claims()
    }
    for name, p, k, _ in TAILS:
        out[name] = check(RULE, k, prep=p, obs=FRAME, grade=GRADE)
    for name, p, o, k in LIVE_ROWS:
        out[name] = check(RULE, k, prep=p, obs=o, grade=GRADE)
    for name, p, o, k in VARIATION:
        out[name] = check(RULE, k, prep=p, obs=o, grade=GRADE)
    out["variation_cold"] = check(RULE, BOUND, prep=PRICED, obs=APERTURE, grade=GRADE)
    out["variation_point"] = check(RULE, DEADLINE, prep=PRICED, obs=DROP, grade=GRADE)
    out["live_boundary"] = check(RULE, LOSS, prep=SHARE + "≥.90", obs=DROP, grade=GRADE)
    out["live_anchor"] = check(RULE, NEAR, prep=MARK, obs=DROP, grade=GRADE)
    out["wingperiod"] = check(RULE, SELECT, prep=MOVIE, obs=FRAME, grade=GRADE)
    out["wing_local_repeat"] = check(
        RULE, SELECT, prep=FIXED + ", single-site periodic read", obs=FRAME, grade=GRADE
    )
    out["wing_transient"] = check(
        RULE, ROOTS, prep=GUARD + ", finite tight window", obs=FRAME, grade=GRADE
    )
    out["wing_no_stock"] = check(RULE, LOWER, prep=FIXED, obs=FRAME, grade=GRADE)
    out["wing_pointwise"] = check(
        RULE, LOWER, prep=WINDOW, obs="minimum amplitude at every site", grade=GRADE
    )
    for name, p, o, k, grade in typical_claims():
        out[name] = check(RULE, k, prep=p, obs=o, grade=grade)
    for name, p, o, k, grade in [
        ("typical_sync", RANDOM, "same subsequence on both sides", POSITIVE, PROB),
        ("typical_probability", GENERIC, JOINT, POSITIVE, PROB),
        ("typical_sparse", FIXED + ", arbitrary biased signs", JOINT, POSITIVE, PROB),
        ("typical_hot", RANDOM, "outward mark limsup ≥.6", BANDS, PROB),
        (
            "typical_clear",
            RANDOM + ", scalar or Pareto minimal powers",
            "persistence",
            "probability zero",
            PROB,
        ),
    ]:
        out[name] = check(RULE, k, prep=p, obs=o, grade=grade)
    for name, p, o, k in [
        (
            "local_variable",
            ANGLE,
            "any silent open band above own outward mark limsup and below .6",
            ONE,
        ),
        ("local_near", MINIMUM, "arbitrary local core edit", TRACK),
        ("local_export", PAIR, BAND, "positive net export in both histories"),
        ("local_multi", SIDE + ", arbitrary edits in the same wing", BAND, CONTRAST),
        ("local_fate", MINIMUM + ", |v|<.6", "opposite genuine edits", "always clears"),
    ]:
        out[name] = check(RULE, k, prep=p, obs=o, grade=GRADE)
    return out
