"""Conditional preparation cost for uninterrupted registration from launch."""

import itertools
from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .stock_filter import require
from .write_balance import BRIDGE, LAUNCH, PHASES, PROFILES, RULE, SETTLE, TERMINAL

PIN = "3f3e5df020fd882778161b27ceb74054062614f05e86b1c4fe74f59a959b330b"
TAIL = "e1bbc2ac36aab98f0d436899fed2c560ac973c494c0a937f243074413fbf91bf"
ROOTS = "1ef19611bcbca6cc08eb346260c507bc11011019595be5375f0d47285ac487c1"
FIXED = "nominal phase zero, small occupied A launches in fixed finite remote coordinates spanning all causal pole tests, other timing empty, active guards"
INWARD = "nominal line, fixed clearance, selected small inward x on left and y on right only, both arms, finite correction bank, both classes populated, exact overlap constraints"
FIELD = "sufficiently wide fixed h aperture every tick from launch at sufficiently small fixed tolerance, nominal exterior initially clipped and total excess <=1e-7"
SIGNED = "small signed core tube from launch with exterior clipped"
TIME = "uninterrupted T complete eight-tick blocks from launch"
GRADE = "conditional local preparation cost"
ERROR = "q>=2 independent smooth errors bounded by C delta gamma^(-T) for some gamma>1"
LIFE = "first departure time grows logarithmically as nonzero compatibility error tends to zero"
VOLUME = "local surviving coordinate volume O(gamma^(-qT))"
SLICE = (
    FIELD + ", regular fixed-power slice with power map submersive on compatible graph"
)
POWER = (
    "nonzero free l2 launch per arm with outward power <= one quarter of inward power"
)
SPLIT = (
    "free spectral decomposition of initial perturbation per independently prepared arm"
)


def companion_ratio(speed):
    """Single free spectral component, relative to the approaching power."""
    v = F(speed)
    require(0 < v <= F(3, 5), "inward velocity")
    return (1 - v) / (1 + v)


def verify(proof, tails, roots):
    require(
        proof["sample_only"] is True
        and proof["tails"] == 4
        and sorted(t["j"] for t in tails) == [-26, -25, 25, 26],
        "tail samples",
    )
    for row in tails:
        lo, hi = map(F, row["in"])
        require(lo <= hi and lo * hi > 0, "inward overlap")
    require(len(roots) == 4 and proof["growing_lower"] == 2, "two brackets")
    points = [F(r["beta"]) for r in roots]
    require(
        points[0] > 1
        and all(x < y for x, y in itertools.pairwise(points))
        and all(
            roots[i]["orientation"] * roots[i + 1]["orientation"] == -1 for i in (0, 2)
        ),
        "disjoint growing crossings",
    )
    require(
        companion_ratio(F(3, 5)) == F(proof["minimum_ratio"]) == F(1, 4),
        "free carrier infimum",
    )
    # Full core l2 discrepancy, not just the endpoint samples.
    e = F(1, 10**7)
    tail = 2 * (1 + F(5, 4) ** 2) * e / 1000 / (1 - F(4, 5) ** 2)
    require(
        tail + 2 * F(144, 100) * e + e < 10 * e
        and 2 * e / 10 + 16 * F(15, 100) ** 2 * 10 * e < F(16, 11 * 2**20),
        "initial clip induction",
    )


ANGULAR = "bbd39bc0fa1017120dd2b75374d15080e76e71c77fbb55436c922cb93069af07"
ANGLES = (
    "exact phase-zero nominal tails on both arms, empty other timing, fixed clearance, "
    "finite angle bank spanning causal conditions, occupied A rotations only at launch, "
    "sufficiently large finite delay fixed before small strength"
)
PROFILE = "initial normalized site powers, class totals, field and references identical to nominal"
DECIDES = "initial power profile and background determine settled clock"
LOSSES = "open subfamily with both final clock losses strictly positive and equal to respective free exports"
ANGULAR_GRADE = "conditional angular preparation existence"
TANGENT = "free tangent lift per arm, positive inward speed at or below 3/5"


def angular_weight(ratio, speed):
    """Inward fraction of the lifted free tangent at one traveling frequency."""
    c, v = F(ratio), F(speed)
    require(0 < v <= F(3, 5), "inward speed")
    carrier = (1 - 4 * c + 4 * c * c) / (5 * (1 + c * c))
    return F(1, 2) + v * F(5, 3) * (carrier - F(1, 2))


def angular_check(box, tails):
    s = F(box["ratio"])
    require(
        s == F(61, 50)
        and F(box["upper"]) == s**8
        and F(box["nominal"]) == F(1, 10**13),
        "nominal growth enclosure",
    )
    X, r0, r1, h0, h1 = box["weights"]
    require(
        min(box["weights"]) > 0
        and 100 * s * s * r0 > 9 * r0 + 10 * s * h1
        and 100 * s * s * r1 > 9 * r1 + 10 * s * h0
        and 100 * s * h0 > 85 * h1 + 42 * r1
        and 100 * s * h1 > 85 * h0 + 18 * r0 + 15 * X
        and 100 * s * s * X > 100 * X + 129 * s * h1,
        "strict comparison vector",
    )
    require(
        sorted(box["sites"]) == sorted(t["j"] for t in tails) == [-26, -25, 25, 26],
        "both arms and parities",
    )
    a, b = F(3, 5), F(4, 5)
    for t in tails:
        right = t["j"] > 0
        ratios = [
            (-1 if right else 1) * F(y) / F(x)
            for x, y in itertools.product(t["in"], t["out"])
        ]
        lo, hi = min(ratios), max(ratios)
        if right:
            require(hi < -2, "passive branch excludes right exception")
        else:
            require(
                -F(177, 1000) < lo <= hi < -F(13, 100)
                and -lo * s**4 < (a + b * lo) * (b - a * hi),
                "left exception beyond pole bound",
            )
        # The numerator and denominator are both decreasing for c<0.
        lower, upper = box["carrier_percent_tenths"][int(right)]
        require(
            [lower, upper] == ([970, 999] if right else [310, 360])
            and lower * (1 + lo * lo) < 200 * (1 - 2 * hi) ** 2
            and 200 * (1 - 2 * lo) ** 2 < upper * (1 + hi * hi),
            "angular carrier interval",
        )


def angular_cases():
    yield "angle_open", TERMINAL, PROFILE, ANGLES, ANGULAR_GRADE
    yield "angle_loss", LOSSES, PROFILE, ANGLES, ANGULAR_GRADE
    yield "angle_profile", DECIDES, PROFILE, ANGLES, ANGULAR_GRADE
    yield "angle_volume", VOLUME, FIELD, ANGLES, GRADE
    yield (
        "angle_split",
        "outward companion power exceeds inward on left and is lower on right",
        TANGENT,
        ANGLES,
        "free linear projection",
    )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    proof = pinned(root / "entrycost/audit.json", PIN)
    verify(
        proof,
        pinned(root / "hiddeninlet/audit.json", TAIL)["tails"],
        pinned(root / "sourcegrowth/audit.json", ROOTS)["rows"],
    )
    hashes["entrycost"] = PIN
    detail = {
        "check": proof,
        "roots": ROOTS,
        "tails": TAIL,
        "causal": hashes["causalrank"],
        "field": hashes["modscatter"],
        "scope": "Fixed spanning launch list. No numerical rate, probability, exact codimension or later recapture claim. Companion is launch power.",
    }
    angular = pinned(root / "angularwrite/audit.json", ANGULAR)
    angular_check(angular, pinned(root / "hiddeninlet/audit.json", TAIL)["tails"])
    hashes["angularwrite"] = ANGULAR
    for name, key, obs, prep, grade in angular_cases():
        time = TIME if key == VOLUME else SPLIT if obs == TANGENT else SETTLE
        add(
            "angularwrite",
            RULE,
            prep,
            obs,
            time,
            key,
            key != DECIDES,
            {
                "check": angular,
                "tail": TAIL,
                "causal": hashes["causalrank"],
                "rank": hashes["writebalance"],
                "entry": PIN,
                "scope": "Phase rank after linear delay limit and then small strength at fixed finite delay. No emitter, practical resolution, or uniform angle estimate.",
            },
            grade=grade,
            fact_id=name,
        )
    for name, key, obs, prep, grade in cases():
        time = SETTLE if key == TERMINAL else SPLIT if key == POWER else TIME
        add(
            "entrycost",
            RULE,
            prep,
            obs,
            time,
            key,
            key != POWER,
            detail,
            grade=grade,
            fact_id=name,
        )


def cases():
    for stem, obs in (("signed", SIGNED), ("field", FIELD)):
        yield "entry_" + stem, ERROR, obs, FIXED, GRADE
        yield "entry_" + stem + "_life", LIFE, obs, FIXED, GRADE
    yield "entry_volume", VOLUME, FIELD, FIXED, GRADE
    yield "entry_slice", VOLUME, SLICE, FIXED, GRADE
    yield "entry_inward", TERMINAL, PHASES, INWARD, LAUNCH
    yield "entry_companion", POWER, SPLIT, INWARD, GRADE


def review(check):
    controls = [
        ("angle_one", TERMINAL, PROFILE, "single arm rotations", ANGULAR_GRADE),
        (
            "angle_empty",
            TERMINAL,
            PROFILE,
            "rotations of a truncated zero exterior",
            ANGULAR_GRADE,
        ),
        (
            "angle_uniform",
            TERMINAL,
            PROFILE,
            "fixed nonzero strength as delay diverges",
            ANGULAR_GRADE,
        ),
        ("angle_all", DECIDES, "complete signed wave", ANGLES, ANGULAR_GRADE),
        ("angle_replay", TERMINAL, PROFILE, ANGLES, "binary64"),
        ("angle_total", BRIDGE, PROFILES, ANGLES, "conditional approximation transfer"),
        (
            "angle_untuned",
            VOLUME,
            FIELD,
            "restricted angles without spanning bank",
            GRADE,
        ),
        ("entry_endpoint", ERROR, "isolated endpoint agreement", FIXED, GRADE),
        ("entry_reentry", LIFE, "registration after recapture", FIXED, GRADE),
        ("entry_rate", "gamma equals slower known crossing", FIELD, FIXED, GRADE),
        ("entry_count", "exactly two compatibility conditions", SIGNED, FIXED, GRADE),
        ("entry_random", "probability under arbitrary prior", FIELD, FIXED, GRADE),
        ("entry_singular", VOLUME, "singular fixed-power slice", FIXED, GRADE),
        ("entry_restricted", ERROR, FIELD, "one prescribed emitter", GRADE),
        ("entry_emitted", POWER, "receiver emission", INWARD, GRADE),
        (
            "entry_global",
            BRIDGE,
            PROFILES,
            INWARD,
            "conditional approximation transfer",
        ),
    ]
    return {
        name: check(RULE, key, obs=obs, prep=prep, grade=grade)
        for name, key, obs, prep, grade in [*cases(), *angular_cases(), *controls]
    }
