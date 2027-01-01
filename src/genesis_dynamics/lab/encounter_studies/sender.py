"""Asymptotic obstruction for repeating the same compact launch across distances."""

from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .stock_filter import require
from .write_balance import RULE

PIN = "68236fc8676c706be34cbc1eb9164034187fa17e7d1eb48f7def5e7996b30264"
CHECK = "94c3607138f607d4ab010fbf4201ae4eb251eb609500483373dd8f199fe32a71"
BASE = (
    "phase-zero nominal infinite line, active guards, fixed finite width L before thresholds, "
    "sufficiently large D and sufficiently small nonzero combined l2 strength t, "
    "identical normalized occupied A additions at +/-(25+D+d+j), 0<=j<L, "
    "one or both arms, no other changes"
)
SIX = BASE + ", d=0..5"
THREE = BASE + ", one shared spatial parity across arms, d=0,2,4"
SIGNED = "continuous signed interior including scalars at all slots on [-24,24], sufficiently small fixed tolerance"
FIELD = "continuous h from launch every native tick on sufficiently wide fixed aperture, sufficiently small fixed tolerance"
TIME = "through ceil(.417 D + 311 ln(1/t)) eight-tick blocks"
ALL = "every placement maintains continuous registration through the bound"
GRADE = "conditional asymptotic prefix exclusion"


def verify(box, fast):
    lo, hi = map(F, box["bracket"])
    scale = box["scale"]
    require(
        lo < F(fast["beta"]) < hi
        and fast["anchor"] == [0, 0, 2]
        and fast["demod_error"] < 1e-12
        and fast["column_error"] < 1e-9,
        "fast root and slot order",
    )
    require(
        box["rows"] == 1336 and box["omitted"] == 10 and F(box["price"]) == F(1, 250),
        "radius and inverse check",
    )
    require(
        box["spacing"] == list(range(6))
        and box["blocks"] == ["417/1000", 311]
        and 311 * (lo - 1) > lo + 1
        and F(417, 1000) > F(5, 12),
        "strict delay slack",
    )
    # Cross-check the independently solved matrix and its quarter-turn sum.
    q = fast["normalized"]
    margins = []
    for i in range(4):
        for j in range(4):
            x = F(q[i][j])
            y = x + (1 if i // 2 == j // 2 else -1) * F(q[i ^ 2][j ^ 2])
            for key, value in (("form", x), ("both", y)):
                a, b = box[key][i][j]
                require(a <= scale * value <= b, "independent saddle value")
        row = box["both"][i]
        margins.append(
            -row[i][1] - sum(max(map(abs, p)) for k, p in enumerate(row) if k != i)
        )
        row = box["form"][i]
        diag = -row[i][1] if i < 2 else row[i][0]
        require(
            F(diag - max(map(abs, row[i ^ 1])), scale)
            > F(box["same_parity"])
            == F(16, 25),
            "parity restriction",
        )
    require(F(min(margins), scale) > F(136, 1000), "paired negativity")
    # Null slopes here are for unnormalized slot coordinates at one saddle.
    for i, slopes in enumerate(fast["slopes"]):
        M = fast["matrix"]
        require(
            min(slopes) < 0 < max(slopes)
            and all(
                abs(M[i][i] + 2 * x * M[i][i + 2] + x * x * M[i + 2][i + 2]) < 1e-10
                for x in slopes
            ),
            "single-arm nulls",
        )
    return min(margins)


POWER_PIN = "67432349422aa6a9997c73dc00dbc0e307755ae49cccaf2dba614448b950c3ca"
FLOOR = BASE + ", t >= (.563)^D"
REVERSE = BASE + ", both global signs independently launched"
ARRIVAL = "continuous registration despite |655-1457x-3038c| >= 8 on full discounted first arrivals"
ONE_PARITY = ", shared single spatial parity, d=0"


def arrival_stats(weighted):
    """Diagnostic only. Supply y_n=rho^n e_n from n=0, both arms.

    No finite recording supplies the theorem's tail or distance guards.
    """
    rows = [(F(left), F(right)) for left, right in weighted]
    powers = [a * a + b * b for a, b in rows]
    total = sum(powers)
    require(total > 0, "nonzero first arrivals")
    x = sum(powers[::2]) / total
    c = sum(a * d + b * e for (a, b), (d, e) in zip(rows[::2], rows[1::2])) / total
    return x, c, abs(655 - 1457 * x - 3038 * c)


def power_check(doc, proof):
    require(
        doc["pin"] == PIN
        and doc["row"] == [655, -1457, -3038]
        and doc["limit"] == 8
        and doc["units"] == 1000,
        "first arrival criterion",
    )
    target = [
        [-802, 0, -1519, 0],
        [0, -802, 0, -1519],
        [-1519, 0, 655, 0],
        [0, -1519, 0, 655],
    ]
    price = max(
        sum(
            max(abs(v - 1000 * k) for v in pair)
            for pair, k in zip(row, ideal, strict=True)
        )
        for row, ideal in zip(proof["form"], target, strict=True)
    )
    require(
        proof["scale"] == 10**6 and price == doc["price_e6"] < 6000,
        "quadratic approximation",
    )
    threshold = F(doc["threshold"])
    w = F(56, 100)
    require(
        threshold == F(563, 1000)
        and (F(3, 5) * (w + 1 / w)) ** 2 < 2
        and w < threshold * F(998, 1000) ** 2,
        "direct term discount",
    )
    lo, hi = map(F, doc["even"])
    require(
        (lo, hi) == (F(35, 1000), F(95, 100))
        and all(
            (abs(655 - 1457 * x) - 8) ** 2 > 3038**2 * x * (1 - x) for x in (lo, hi)
        ),
        "parity share",
    )
    a, b = doc["balanced"]
    l, h = doc["uncorrelated"]
    require(
        (a, b, l, h) == (-27, -21, 444, 456)
        and 655 - F(1457, 2) - 3038 * F(a, 1000) > 8
        and 655 - F(1457, 2) - 3038 * F(b, 1000) < -8
        and 1457 * l < 647000
        and 663000 < 1457 * h,
        "conditional slices",
    )


def power_cases():
    for label, base in (("floor", FLOOR), ("reverse", REVERSE)):
        for tag, obs in (("signed", SIGNED), ("field", FIELD)):
            name = f"sender_{label}_{tag}"
            yield name + "_arrival", ARRIVAL, obs, base + ", d=0"
            yield name + "_adjacent", ALL, obs, base + ", d=0,1"
            yield name + "_parity", ALL, obs, base + ONE_PARITY


def cases():
    for name, prep in (("six", SIX), ("parity", THREE)):
        for tag, obs in (("signed", SIGNED), ("field", FIELD)):
            yield f"sender_{name}_{tag}", ALL, obs, prep


RELEASE_PIN = "f29cc6601a5a50efc54ab31cfbd000a601377de8edcdb2b706d17bee3bf8a67c"
LOCAL_PIN = "eed02c4f0a5248b68d722fc595128d6bf7be97db7cb4cadffc774b1ac17e8105"
RELEASE = (
    "phase-zero nominal synchronized infinite line, B dark, active guards, sufficiently large D, "
    "fixed finite L, identical normalized occupied A additions at +/-(25+D+d+j), 0<=j<L, "
    "one or both arms, .563^D <= combined norm t <= .0001, paired A,B radii [.10,.15] "
    "and h in [0,1] prescribed identically on translated patches or left untouched, no later edits"
)
RELEASE_TIME = "through 44 + ceil(.417 (D+1) + 311 ln(1/t)) eight-tick blocks"
RELEASE_READ = ARRIVAL + " from isolated A release at tick 352"


def release_cases():
    for tag, obs in (("signed", SIGNED), ("field", FIELD)):
        name = "farrelease_" + tag
        yield name + "_arrival", RELEASE_READ, obs, RELEASE + ", d=0"
        yield name + "_adjacent", ALL, obs, RELEASE + ", d=0,1"
        yield name + "_parity", ALL, obs, RELEASE + ONE_PARITY


def arrival_mismatch(propagated, actual):
    """Relative squared residual after one real fit across both discounted arms.

    The comparison input must already include the extra site of free transfer.
    Equal finite windows give diagnostics only. Keep the full tails for exclusion.
    """

    def vector(rows):
        return [F(v) for left, right in rows for v in (left, right)]

    a, b = vector(propagated), vector(actual)
    ab = sum(x * y for x, y in zip(a, b, strict=True))
    scale = sum(x * x for x in a) * sum(y * y for y in b)
    require(scale > 0, "two nonzero arrivals")
    return 1 - ab**2 / scale


def diagnostic_bounds():
    # Rayleigh quotient change <= spectral diameter times sine of line angle.
    limit = F((147 - 2 * 8) ** 2, 1457**2 + 3038**2)
    require(limit > F(15, 10000), "projective margin")
    # Each boundary quadratic has one root per interval. The correlation
    # sign follows from the numerator, and reflected intervals miss both.
    lo, hi, u, v = (F(n, 1000) for n in (39, 42, 939, 943))
    for k in (647, 663):

        def poly(x, k=k):
            return (k - 1457 * x) ** 2 - 3038**2 * x * (1 - x)

        require(
            poly(lo) > 0 > poly(hi)
            and poly(u) < 0 < poly(v)
            and 1457 * hi < k < 1457 * u
            and 1 - hi > v,
            "one-arm limit",
        )
    # With opposite relative signs the paired tests have the same c term.
    determinant = F(1, 4) - F(8, 1457) ** 2 - F(163, 6076) ** 2
    require(determinant > F(249, 1000), "equal-movie rank margin")
    return str(limit)


def diagnostic_cases():
    common = (
        "nominal phase-zero active negative line, fixed finite patch width, B dark, "
        "sufficiently large distances, each launch under farrelease guards including "
        ".563^distance <= t <= .0001, full discounted isolated arrivals from tick 352"
    )
    fixed = (
        common
        + ", fixed normalized one-arm release up to independent moving-class signs"
    )
    for tag, obs in (("signed", SIGNED), ("field", FIELD)):
        name = "farrelease_" + tag
        yield (
            name + "_movie",
            "both register along a sequence whose aligned normalized isolated power movies converge together on every fixed finite window",
            obs,
            common
            + ", D and D+1, same single arm, at least one normalized carrier bounded below by fixed eta>0",
        )
        yield (
            name + "_distance",
            "both register with relative squared real-fit residual <= .0015 against first release propagated one extra site",
            obs,
            common + ", arbitrary admissible changes between D and D+1",
        )
        yield (
            name + "_limit",
            "successful subsequential limit outside c^2=x(1-x) with either .039<x<.042 and c>0 or .939<x<.943 and c<0",
            obs,
            fixed,
        )
        yield name + "_signs", ALL, obs, fixed + ", D and D+1"


def release_check(doc, native):
    C, tau = F(16, 11), F(1, 2**20)
    upper, lower, wave = (F(doc[k]) for k in ("upper", "lower", "wave"))
    q = (
        12
        * C
        / (C + 152 * F(149, 1000) ** 2) ** 2
        * 10
        * C
        / (C + 50 * F(119, 1000)) ** 2
    )
    require(
        doc["pin"] == POWER_PIN
        and (upper, lower, wave) == (F(1, 10000), F(563, 1000), F(56, 100))
        and q == F(doc["contraction"]) < F(1, 4) < wave**2
        and wave < lower * F(998, 1000) ** 2,
        "release transfer margins",
    )
    h = F(1, 10)
    for _ in range(160):
        h = max(0, F(12, 13) * h - tau / 2)
    require(
        h == 0
        and doc["reset"] == 341
        and doc["restart"] == 44 * 8
        and 3 * upper**2 < F(1, 10**7)
        and 2 * F(1, 10**8) + 16 * F(15, 100) ** 2 * F(1, 10**6) < C * tau,
        "release clip",
    )
    rows = native["rows"]
    require(
        native["n"] > 704
        and len(rows) == 5
        and [r["h0"] for r in rows] == [0, 0.1, 1, 1, 1],
        "local controls",
    )
    for r in rows:
        h = r["H1"]
        forward = ((0.6 * (1 - h * h) + 1.6 * h) / (1 + h * h)) ** 2
        a, b = r["B3_fraction_0_2"]
        require(
            r["amplitude"] == float(upper)
            and r["guard"] > 0
            and r["power_drift"] < 2e-10
            and r["last_h"] < 341
            and r["hmax"]["341"] == r["hmax"]["352"] == 0
            and max(abs(b - forward), abs(a + b - 1)) < 1e-9,
            "local turn and reset",
        )
    return [r["B3_fraction_0_2"][1] for r in rows]


TWO_PIN = "25cb68e6b6caa330c6f4560f8e4d5603368c9b3901d74662ad06352cdea6f250"
TWO_GRADE = "conditional simultaneous leading cancellation only"
TWO_TARGET = "both limiting quadratic readings can vanish at both placements"
WIDTHS = (("inward", 4), ("paired", 2))


def two_rate_check(doc, fast, slow):
    lo, hi = (F(r["beta"]) for r in doc["roots"])
    require(
        [r["orientation"] for r in doc["roots"]] == [1, -1]
        and lo < F(slow["beta"]) < hi < F(fast["bracket"][0])
        and doc["time"] == 10200
        and 10200 * (lo - 1) > lo + 1,
        "two disjoint growth rates and deadline",
    )
    require(
        F(doc["defect"]) < F(7, 100)
        and F(doc["row"]) < F(14, 10**8)
        and slow["anchor"] == [1, 2, 1]
        and len(doc["test"]) == 2,
        "slow inverse and source",
    )
    # On the right wing the whole form is negated, including its cross term.
    q = slow["normalized"]
    bounds = ((6, 11), (-5, -3), (60, 120))
    for i, arm in enumerate(doc["test"]):
        for (low, high), pair, value in zip(
            bounds, arm, (q[i][i], q[i + 2][i + 2], q[i][i + 2]), strict=True
        ):
            a, b = (F(x, doc["scale"]) for x in pair)
            require(
                F(low, 1000) < a <= (-1) ** i * F(value) <= b < F(high, 1000),
                "slow independent projection",
            )
    # The swapped readings differ by (a-d)(2x-1).
    dx = F(1, 2000) / F(9, 1000)
    require(
        F(1, 4) - dx**2 > F(49, 100) ** 2
        and 2 * F(6, 100) * F(49, 100) > F(11, 1000) + F(1, 2000),
        "slow rank-one exclusion",
    )
    matrix = fast["form"]
    for a in matrix[0][0]:
        for d in matrix[2][2]:
            for k in matrix[0][2]:
                require(abs(a + d) < 2 * abs(k), "fast left cancellation")
    require(11 + 5 < 2 * 60, "slow cancellation")


def two_cases():
    common = (
        "phase-zero nominal synchronized negative infinite line, active guards, B dark, "
        "sufficiently large D and D+1, fixed aperture, same single arm, identical aligned "
        "isolated normalized free site-power movies from release, each t >= .563^distance, "
        "consecutive available slots including internal zeros"
    )
    for label, protocol, lag in (
        ("quiet", "quiet preformed normalized A at launch, sufficiently weak t", 0),
        ("active", "farrelease patches t <= .0001, width after 352 native ticks", 44),
    ):
        for kind, width in WIDTHS:
            for tag, obs in (("signed", SIGNED), ("field", FIELD)):
                yield (
                    f"tworates_{label}_{kind}_{tag}",
                    ALL,
                    obs,
                    f"{common}, {protocol}, {kind} width <= {width}",
                    f"{lag} + ceil(.417 (D+1) + 10200 ln(1/t)) eight-tick blocks per trial",
                )


def leading_cases():
    for kind, width in WIDTHS:
        yield (
            f"tworates_{kind}_construction",
            TWO_TARGET,
            "normalized limiting forms at fast and slow rates",
            (
                f"quiet left {kind} width {width + 1}, even D and D+1, common normalized free movie, "
                "two-rate interpolated D-dependent preparation with odd coefficients reversed"
            ),
        )


def register(add, hashes):
    proof = pinned(ROOT / "work/geodesic_correspondence/sender/audit.json", PIN)
    fast, slow = pinned(ROOT / "work/geodesic_lab/natural/saddle_form.json", CHECK)
    margin = verify(proof, fast)
    hashes["sender"] = PIN
    doc = pinned(
        ROOT / "work/geodesic_correspondence/senderpower/audit.json", POWER_PIN
    )
    power_check(doc, proof)
    hashes["senderpower"] = POWER_PIN
    release = pinned(
        ROOT / "work/geodesic_correspondence/farrelease/audit.json", RELEASE_PIN
    )
    native = pinned(ROOT / "work/geodesic_lab/natural/sender_release.json", LOCAL_PIN)
    forward = release_check(release, native)
    hashes["farrelease"] = RELEASE_PIN
    two = pinned(ROOT / "work/geodesic_correspondence/tworates/audit.json", TWO_PIN)
    two_rate_check(two, proof, slow)
    hashes["tworates"] = TWO_PIN
    evidence = {
        "receipt": two,
        "independent": CHECK,
        "fast": PIN,
        "restart": RELEASE_PIN,
        "scope": "Two carrier zeros required in every limiting normalized shape. Four conjugate roots rule out inward degree <=3. Distinct outward transfer values rule out paired degree <=1. Larger widths attain only limiting zeros. No finite onset or positive survival inference.",
    }
    for name, key, obs, prep, time in two_cases():
        add(
            "tworates",
            RULE,
            prep,
            obs,
            time,
            key,
            False,
            evidence,
            grade=GRADE,
            fact_id=name,
        )
    for name, key, obs, prep in leading_cases():
        add(
            "tworates",
            RULE,
            prep,
            obs,
            "D tends to infinity",
            key,
            True,
            evidence,
            grade=TWO_GRADE,
            fact_id=name,
        )
    bound = diagnostic_bounds()
    for name, key, obs, prep in diagnostic_cases():
        add(
            "farrelease",
            RULE,
            prep,
            obs,
            "each launch through 44 + ceil(.417 (distance+1) + 311 ln(1/t)) eight-tick blocks",
            key,
            False,
            {
                "arrival": POWER_PIN,
                "asymptotic_squared_lower_bound": bound,
                "scope": "Conditional on full arrival concentration. A fixed single arm has common phase in its first nonzero quadrature jet. Equal normalized free movies force class signs. Joint success then needs opposite relative signs, determinant > .249 and normalized carrier O(D^-1/2). No effective frame count or tolerance.",
            },
            grade=GRADE,
            fact_id=name,
        )
    for name, key, obs, prep in release_cases():
        add(
            "farrelease",
            RULE,
            prep,
            obs,
            RELEASE_TIME,
            key,
            False,
            {
                "receipt": release,
                "local_control": LOCAL_PIN,
                "native_forward_only": forward,
                "scope": "Compute full discounted first arrivals after 352 isolated native ticks with quiet defaults. Native controls test only the sender. No finite distance cutoff, sufficiency, spontaneous emission or permanent loss inferred.",
            },
            grade=GRADE,
            fact_id=name,
        )
    for name, key, obs, prep in power_cases():
        add(
            "senderpower",
            RULE,
            prep,
            obs,
            TIME,
            key,
            False,
            {
                "receipt": doc,
                "scope": "Necessary only. x is the even share of full first arrivals weighted by rho^n, c the paired even-odd inner product divided by total squared norm. No finite-trace decision.",
            },
            grade=GRADE,
            fact_id=name,
        )
    data = {
        "causal": hashes["causalrank"],
        "entry": hashes["entrycost"],
        "independent": CHECK,
        "single_arm_null_slopes_raw": fast["slopes"],
        "paired_margin": str(F(margin, proof["scale"])),
        "scope": "A single saddle can cancel. No effective thresholds or failing offset. Loss of continuous registration permits later recapture.",
    }
    for name, key, obs, prep in cases():
        add(
            "sender", RULE, prep, obs, TIME, key, False, data, grade=GRADE, fact_id=name
        )


def review(check):
    controls = [
        ("tworates_early", ALL, SIGNED, "only 311 log horizon"),
        ("tworates_patch", ALL, FIELD, "active source narrow only before release"),
        ("tworates_holes", ALL, SIGNED, "few occupied sites at arbitrary separations"),
        ("tworates_unequal", ALL, FIELD, "different normalized isolated movies"),
        *(
            (name + "_survival", ALL, SIGNED, prep)
            for name, _, _, prep in leading_cases()
        ),
        ("farrelease_snapshot", ALL, FIELD, "same initial site powers only"),
        (
            "farrelease_vanishing",
            ALL,
            SIGNED,
            "changing one-arm profiles with vanishing carriers",
        ),
        ("farrelease_two_arms", ALL, SIGNED, "two arms with independent sign changes"),
        (
            "farrelease_fit",
            ALL,
            FIELD,
            "changed releases with separate real fits per arm",
        ),
        ("farrelease_raw", ARRIVAL, SIGNED, RELEASE + ", d=0"),
        ("farrelease_retuned", ALL, FIELD, "patch scalars retuned after translation"),
        ("farrelease_large", ALL, SIGNED, "release t above .0001"),
        ("farrelease_finite", ALL, FIELD, "finite sender controls at known D"),
        ("sender_below", ARRIVAL, FIELD, BASE + ", one sign below floor"),
        ("sender_enough", "criterion sufficient for retention", FIELD, FLOOR + ", d=0"),
        ("sender_tail", ARRIVAL, "truncated arrival samples", FLOOR + ", d=0"),
        ("sender_one_sign", ALL, SIGNED, BASE + ", one sign, d=0,1"),
        ("sender_fixed", ALL, FIELD, "specific finite D and t"),
        ("sender_short", ALL, SIGNED, BASE + ", d=0,2,4 without parity restriction"),
        (
            "sender_split",
            ALL,
            SIGNED,
            BASE + ", different parities on the two arms, d=0,2,4",
        ),
        ("sender_tuned", ALL, SIGNED, "distance-dependent correction inside panel"),
        ("sender_wide", ALL, SIGNED, "width grows with distance"),
        ("sender_raw", ALL, SIGNED, "identical raw rail increments"),
        ("sender_blank", ALL, SIGNED, "zero launch"),
        ("sender_return", ALL, "endpoint or late recapture", SIX),
        ("sender_fate", "at least one clock destroyed", SIGNED, SIX),
        ("sender_single", "the first placement fails", SIGNED, SIX),
        ("sender_other", ALL, SIGNED, "continuous source or unused timing"),
    ]
    return {
        **{
            name: check(RULE, key, obs=obs, prep=prep, grade=TWO_GRADE)
            for name, key, obs, prep in leading_cases()
        },
        **{
            name: check(RULE, key, obs=obs, prep=prep, grade=GRADE)
            for name, key, obs, prep in [
                *(row[:4] for row in two_cases()),
                *cases(),
                *power_cases(),
                *release_cases(),
                *diagnostic_cases(),
                *controls,
            ]
        },
    }
