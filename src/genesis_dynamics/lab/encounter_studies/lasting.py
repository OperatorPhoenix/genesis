"""Prepared same-distance writes and an independent unwritten-clock read control."""

from fractions import Fraction as F
from itertools import pairwise, product
from math import comb

from . import oneflash
from .entry_cost import ANGULAR
from .entry_cost import PIN as ENTRY_COST
from .entry_cost import TAIL as INLET
from .fabric_freeze import ROOT, pinned
from .paired_write import BASE, COUNT, TAIL
from .sender import PIN, TWO_PIN
from .stock_filter import require
from .write_balance import JOINT, RULE, SEAM, WAVE

LIMIT = "91f3296965452ed9179f93417297ef3eb87f3d18f21363f3863abbc42aee401e"
RAW = "0c772c55283653d828e343b294271ace0fb9c389584e9342edcb47af68f75cf4"
PRECISE = "90ad56320d8ccc2bcc3a1f05828b991cfdcd0811ea713130937d692ee232e43f"
PREP = BASE + (
    ", phase zero, left at -25-D outward, D sufficiently large multiple of four, "
    "fixed sufficiently large N before D, width 8+2N, t=(4/5)^D, tangent at -26, tuned "
    "same-distance pair differing by odd local coefficient reversal, B empty, nominal medium"
)
GRADE = "conditional analytic settlement, directed limits D then N"
OBS = "settled class power changes and free wing exports divided by t²"
CORE = "some matched pair settles to distinct clocks despite identical initial site powers, class totals, medium and isolated power movies"
SIGN = "even core loses >.12 and odd gains >.10 for plus, reverse for minus"
FREE = "free total >1.015 for plus and <.985 for minus, right even minus odd >.22 and <−.22 respectively"
CONTROL = "nominal unwritten rounded clock, initial B x left and y right at ±(19+n), s=.0005, n=4,8,12,16"
INNER = "normalized B power at ±18 divided by s² .6^(2n−2)"
REMOTE = "finite native arithmetic control"


def limits(doc, inlet, matrix):
    require(
        doc["pins"]
        == {
            "tailmatch": TAIL,
            "sender": PIN,
            "tworates": TWO_PIN,
            "hiddeninlet": INLET,
            "writewave": WAVE,
        }
        and doc["scale"] == 10**8
        and doc["order"]
        == [
            "change_even",
            "change_odd",
            "left_even",
            "left_odd",
            "right_even",
            "right_odd",
            "free_total",
        ]
        and [row["sign"] for row in doc["limits"]] == [1, -1],
        "limit protocol",
    )
    (site,) = [s for s in inlet["tails"] if s["j"] == -26]
    # Monotone on the small interval of -y/x. T=(-y,x)/norm.
    ratios = [-F(y) / F(x) for x, y in product(site["in"], site["out"])]
    require(0 < min(ratios) < max(ratios) < 1, "tangent orientation")
    alpha = [F(4, 5) * (r + F(1, 2)) ** 2 / (1 + r * r) for r in ratios]

    def covers(box, values):
        return (
            box[0] <= min(values) * doc["scale"] <= max(values) * doc["scale"] <= box[1]
        )

    require(covers(doc["alpha"], alpha), "incident share")
    for trial in doc["limits"]:
        sign = trial["sign"]
        # Sine on local odd slots maps to even left. Cosine maps to odd left.
        power = []
        for row in matrix["out"]:
            y = [F(sign * i + j, matrix["scale"]) for i, j in product(row[0], row[2])]
            require(min(y) * max(y) > 0, "carrier orientation")
            power.append((min(y) ** 2, max(y) ** 2))
        for a, l, r, u, v in product((min(alpha), max(alpha)), *power):
            right = [a * r / 2, a * v / 2]
            left = [(1 - a + a * l) / 2, (1 - a + a * u) / 2]
            free = sum(left + right)
            changes = [F(1, 2) - x - y for x, y in zip(left, right, strict=True)]
            require(
                all(
                    covers(box, [val])
                    for box, val in zip(
                        trial["boxes"], changes + left + right + [free], strict=True
                    )
                ),
                "directional enclosure",
            )
            require(
                -sign * changes[0] > F(12, 100)
                and sign * changes[1] > F(1, 10)
                and sign * (right[0] - right[1]) > F(22, 100)
                and sign * (free - 1) > F(15, 1000),
                "directional stock signs",
            )


def remote_check(raw, precise):
    require([r["n"] for r in raw] == [4, 8, 12, 16], "sample distances")
    for row, ref in zip(raw, precise, strict=True):
        require(
            row["n"] == ref["n"]
            and row["s"] == 0.0005
            and row["clip"] == 0
            and row["field_pre_error"] < 1e-14
            and row["front"] < 1e-14
            and row["guard"] > 0,
            "precontact",
        )
        for h, p, q in zip(ref["h"], ref["inner"], ref["outer"], strict=True):
            H = F(h)
            R = ((4 * (1 - H * H) - 6 * H) / (5 * (1 + H * H))) ** 2
            require(max(abs(F(p) + R - 1), abs(F(q) - R)) < F(2, 10**47), "first read")
    require(
        not raw[-1]["side_order_correct"]
        and max(map(abs, raw[-1]["inner_error"])) > 1.21e-9,
        "precision null",
    )


ECHO = "3617222cc80d376759776eadf3d04cbecfd8526628a892f7846359c49e567535"
DC = "3808434ac9f8dd988a9c347d3cfe5c3cb9548a1bb1b58214853b7ea7d620ec09"
READ_PREP = PREP.replace("occupied timing only", "writer on occupied timing").replace(
    "B empty",
    "same small B probes s at ±(19+n) from tick zero, inward x left and y right, sufficiently large n multiple of four after N,D",
)
READ_GRADE = "analytic first contact, normalized limits n then D then N"
READ_SIGN = "versus probes on blank clock, plus increases left and decreases right, minus reverses both, magnitudes >4e−6 t²"


def echo_check(doc, independent):
    require(
        doc["pins"]["lasting"] == LIMIT and min(doc["det"]) * 10**6 > doc["scale"],
        "clock inverse",
    )

    def inside(x, bounds, scale):
        return bounds[0] <= F(x) * scale <= bounds[1]

    require(
        inside(independent["det"], doc["det"], doc["scale"]), "independent determinant"
    )
    for row, box in zip(independent["dc"], doc["stock"], strict=True):
        for x, bounds in zip(row, box, strict=True):
            require(inside(x, bounds, doc["scale"]), "tail-inclusive derivative")
    for sign, row, box in zip(
        (1, -1), independent["outputs"], doc["limiting_inner_change"], strict=True
    ):
        for direction, x, bounds in zip((sign, -sign), row, box, strict=True):
            require(
                inside(x, bounds, doc["unit"])
                and min(direction * v for v in bounds) * 10**6 > 4 * doc["unit"],
                "signed inner echoes",
            )
    require(len(doc["prefix"]) == 12, "prefix examples")
    for n, h, t in doc["prefix"]:
        H = F(h)
        require(
            n in (4, 8, 12, 16)
            and F(t) == ((3 * (1 - H * H) + 8 * H) / (5 * (1 + H * H))) ** 2,
            "transmission",
        )


BALANCE = "e8d0be50d08bc507df647fc67f82af00b6ffb1b024e69999f5f4d3c1cdb1a1cb"
BAL_GRADE = "analytic five-condition existence, unprobed settlement"
BAL_PREP = (
    PREP
    + ", parity filters with tuned spectral overlap, both causal residuals zero per sign and plus stock equation zero"
)
BAL_READ = READ_PREP + ", same balanced writer pair chosen before adding reader"
NEUTRAL = "some plus trial has exact zero net settled clock change with positive even gain offset by odd loss"
EXPORT = "right odd minus even >.02 for plus, reversed right even minus odd >.04 and free total >1.005"
PORT = "relative to blank first contact, balanced left negative right positive, reversed opposite"


def balance_check(doc, limits, dc):
    unit = doc["unit"]
    require(
        doc["pins"]["firstecho"] == ECHO
        and doc["pins"]["lasting"] == LIMIT
        and unit == 10**12,
        "balanced provenance",
    )
    plus, minus = (row["boxes"] for row in limits["limits"])
    # Bracket the fifth equation on the bilateral extension. A physical
    # history also needs the four causal conditions, independent of this sign.
    for p, m in product(plus[-1], minus[-1]):
        p, m = F(p, limits["scale"]), F(m, limits["scale"])
        c = (2 - p - m) / (p - m)
        require(doc["overlap"][0] <= unit * c <= doc["overlap"][1], "overlap enclosure")
        for x in (-151, -148):
            gap = ((1000 + x) * p + (1000 - x) * m) / 2000 - 1
            require((gap if x == -148 else -gap) > F(1, 100000), "net sign bracket")
    a, b = doc["balanced"], doc["reversed"]
    require(
        a[0][0] > 0 > a[1][1]
        and a[6][0] <= unit <= a[6][1]
        and max(a[0][0], -a[1][1]) <= min(a[0][1], -a[1][0])
        and 100 * (a[5][0] - a[4][1]) > 2 * unit
        and 100 * (b[4][0] - b[5][1]) > 4 * unit
        and 200 * b[6][0] > 201 * unit,
        "class and right export margins",
    )
    # Check signs with the independent DC slope, applying exact neutrality
    # before multiplying to avoid decorrelating two nearly cancelling terms.
    for i, ((x, y), inner, other) in enumerate(
        zip(dc["J"], doc["inner"], doc["other"], strict=True)
    ):
        sign = 2 * i - 1
        require(
            min(sign * v for v in inner) > 0 and min(-sign * v for v in other) > 0,
            "opposite normalized first contacts",
        )
        require(
            all(sign * (x - y) * u > 0 for u in a[0])
            and all(sign * (x * u + y * v) < 0 for u, v in product(*b[:2])),
            "independent echo direction",
        )


DRIFT = "dd0f23a01ef60faab46be3c3927f28b9c210a133d601f2d4fd2827e598ea6bd4"
DRIFT_PREP = BAL_PREP + ", unprobed exactly balanced plus writer only"
DRIFT_OBS = "whole normalized A signal first power moment without stock division, per two-tick walk"
DRIFT_GRADE = "analytical late slope first, then D, then N"
SHIFT = "late slope minus initial chord slope divided by t² lies strictly between -4.47e-7 and -4.46e-7"
AFFINE = "total power first moment is affine in walk number"


def drift_check(doc, balance, limits, matrix):
    require(
        doc["pins"]
        == {
            "balancedwrite": BALANCE,
            "lasting": LIMIT,
            "writewave": WAVE,
            "angularwrite": ANGULAR,
        }
        and doc["unit"] == 10**15
        and F(556, 1000) ** 2 < F(4, 5) ** 3,
        "drift provenance and tail",
    )

    def enclose(values):
        return [min(values) * doc["unit"] // 1, -(-max(values) * doc["unit"] // 1)]

    left = []
    for j in (0, 2):
        row = matrix["out"][j]
        terms = [
            (F(a, matrix["scale"]), F(b, matrix["scale"]), F(c, balance["unit"]))
            for a, b, c in product(row[0], row[2], balance["overlap"])
        ]
        for slopes in (
            [a + b * c for a, b, c in terms],
            [b + a * c for a, b, c in terms],
        ):
            require(min(slopes) * max(slopes) > 0, "left projection monotonicity")
        values = [(a + b * c) ** 2 + (1 - c * c) * b * b for a, b, c in terms]
        left.append((min(values), max(values)))
    require([enclose(v) for v in left] == doc["left"], "left classes")
    alpha = [F(a, limits["scale"]) for a in limits["alpha"]]
    # Exact total neutrality removes the large shared companion term.
    back = [a * (x + y) / 2 for a, x, y in product(alpha, *left)]
    delta = [-F(6, 5) * v for v in back]
    require(
        enclose(back) == doc["return_power"]
        and enclose(delta) == doc["change"]
        and enclose([F(3, 5) * (2 * a - 1) for a in alpha]) == doc["before"]
        and -F(447, 10**9) < min(delta) <= max(delta) < -F(446, 10**9),
        "net slope",
    )


RESET = "e5c84cc4eecb8fcb7e7b6833a18696c36bcbff2a8ffcbd37deb9043ad2f9594e"
RESET_PREP = (
    PREP
    + ", independently adjusted share and overlap, six simultaneous zeros, both class balances imposed only on u"
)
RESET_READ = READ_PREP + ", same six-condition pair selected before probing"
RESET_GRADE = "analytical two-stock reset and registered reversal"
RESET_U = RESET_PREP + ", unprobed u only"
RETURN = "u settles to nominal clock in both class powers and local state, odd-slot reversal settles to a different clock"
REVERSE = "reversal loses >.07 even, gains >.06 odd and loses >.01 total in t² units"
RESET_SHIFT = "late slope minus initial chord divided by t² strictly between -4.42e-7 and -4.41e-7"
RESET_PORT = "u ratios approach blank at fixed write, reversal increases left and decreases right for sufficiently late read"


def reset_check(doc, matrix, limits):
    unit = doc["unit"]
    require(
        unit == 10**14
        and all(
            doc["pins"][k] == p
            for k, p in (
                ("lasting", LIMIT),
                ("writewave", WAVE),
                ("firstecho", ECHO),
                ("balanceddrift", DRIFT),
            )
        ),
        "reset dependencies",
    )
    # Independent rational center solve. The directed boxes supply margins.
    rows = [
        tuple(F(sum(row[i]), 2 * matrix["scale"]) for i in (0, 2))
        for row in matrix["out"]
    ]

    def outgoing(x, z):
        return [x * a * a + (1 - x) * b * b + 2 * z * a * b for a, b in rows]

    def deficits(x, z):
        l, r, u, v = outgoing(x, z)
        return x - l - r, 1 - x - u - v

    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    a, b = deficits(1, 0), deficits(0, 0)
    dx, dz = (
        [p - q for p, q in zip(deficits(i, j), b, strict=True)]
        for i, j in ((1, 0), (0, 1))
    )
    jac = det(dx, dz)
    x, z = -det(b, dz) / jac, -det(dx, b) / jac
    require(deficits(x, z) == (0, 0), "two independent stocks")
    alpha = F(sum(limits["alpha"]), 2 * limits["scale"])
    left, right, odd_l, odd_r = [alpha * w for w in outgoing(x, z)]
    for key, values in (
        ("gram", [x, 1 - x, z, x * (1 - x) - z * z]),
        ("weights", [x + z, 1 - x + z, -2 * z]),
        ("left", [left, odd_l]),
        ("right", [right, odd_r]),
        ("reverse_stock", [alpha * d for d in deficits(x, -z)]),
    ):
        require(
            all(
                lo <= unit * v <= hi
                for (lo, hi), v in zip(doc[key], values, strict=True)
            ),
            key,
        )
    for key, val in (
        ("basis", det(a, b)),
        ("jacobian", jac),
        ("change", -F(6, 5) * (left + odd_l)),
    ):
        lo, hi = doc[key]
        require(lo <= unit * val <= hi < 0, key)
    e, o = doc["reverse_stock"]
    l, r = doc["reverse_read"]
    require(
        doc["gram"][3][0] * 1000 > 169 * unit
        and min(w[0] for w in doc["weights"]) * 10 > unit
        and 100 * e[1] < -7 * unit
        and 100 * o[0] > 6 * unit
        and 100 * (e[1] + o[1]) < -unit
        and -442 * unit
        < 10**9 * doc["change"][0]
        <= 10**9 * doc["change"][1]
        < -441 * unit
        and l[0] * 10**6 > 2 * unit
        and r[1] * 10**6 < -3 * unit,
        "reset margins",
    )


ALIAS = "2fcdf39930636cca737719e5b6252f3e733a036513f7a48f6df439730fca45da"
FAMILY = (
    "occupied phase-zero scattering, every regular exact two-stock reset family "
    "including smooth auxiliary velocity bins and correlated presets"
)
CAL = "single bounded real quadratic free reading on joint waves, W^8 invariant, balanced to o(t²)"
MICRO = (
    "time-independent microscopic reading conserved throughout these histories near this clock, vanishing mixed response "
    "for escaping groups with disjoint ordered velocity intervals including same wing and preceding unions"
)
CLASS = "one common pair of real weights on occupied class powers"
ORDER = "conditional common free calibration"
SUB = "conditional simultaneous subsequential limits, remote first"
EXACT = "conditional small fixed amplitude on remote free tests at this clock"


def calibration_check(doc, independent):
    require(
        doc["pins"]["writejoint"] == JOINT and doc["pins"]["seamcharge"] == SEAM,
        "joint and alias scopes",
    )
    require(0 <= F(doc["alias"]) < 1, "directed mixed inverse")
    for k in ("base", "alias"):
        require(
            0 <= independent[k]["error"] < 1e-12
            and 0 <= independent[k]["residual"] < 1e-12,
            "empty line phase",
        )
    require(
        min(independent[k]["minimum"] for k in ("same", "mixed", "other")) > 0.06,
        "independent detuned check",
    )
    # Positive reset combination and two independent directions matter separately.
    require(
        doc["basis"][1] < 0 and min(w[0] for w in doc["weights"]) > 0,
        "regular auxiliary completions",
    )


def law_cases():
    yield "free", CLASS, CAL, ORDER
    yield "weak", CLASS, MICRO + ", local C¹,¹, t² scale", SUB
    yield (
        "lip",
        "zero combined response at scale t",
        MICRO + ", local Lipschitz, t scale",
        "iterated limit, remote first",
    )
    yield "smooth", CLASS, MICRO + ", local C²", EXACT


TWIN = "1f0c927fb4facf3726c28c17fe7c6f793c6088f41b97d4a47a45a3c4da7f91a6"
TWIN_CHECK = "a7244bead17980bfeeb475f0021d030180d927973dafdbcae79ede6a73b5c467"
TWIN_PREP = BASE + (
    ", phase zero, compact left tangent pair at -25-D, odd local reversal, two tuned bands, "
    "same joint norm t=(4/5)^D, sufficiently large fixed filter then sufficiently large D multiple of four"
)
TWIN_READ = (
    TWIN_PREP.replace("occupied timing only", "occupied writer")
    + ", add matched weak inward B probes at ±(19+n), n multiple of four"
)
TWIN_GRADE = "conditional analytic twin reset, unprobed"
TWIN_NULL = "both first inner ratios approach blank at fixed writer as delay grows"
FAST = "right power j/n>.5 at late A walks n, plus minus reversal divided by t²"
SLOW = "right power .35<j/n<.45 at late A walks n, plus minus reversal divided by t²"
UP = "even >.009, odd <−.007 and sum >.0013"
DOWN = "even <−.009, odd >.007 and sum <−.0013"
DELTA = "late slope plus minus reversed divided by t² in (.000261,.000262)"


def twin_check(doc, independent):
    unit = doc["unit"]
    require(
        unit == 10**12
        and doc["pins"]
        == {
            "sameclock": RESET,
            "seamcharge": SEAM,
            "writewave": WAVE,
            "lasting": LIMIT,
        },
        "two-band frame",
    )

    def inside(pair, x):
        require(pair[0] <= unit * x <= pair[1], "independent two-band value")

    for bounds, value in zip(
        [*doc["unknowns"], doc["norm"]], independent["xy_pqW"], strict=True
    ):
        inside(bounds, value)
    require(all(hi < 0 for _, hi in doc["jacobians"]), "both reset systems regular")
    inside(doc["slow"], independent["speed"][1])
    inside(doc["inward"], independent["alpha"][1])
    values = independent["values"]
    for band, side, sign in (("carrier", "A", 1), ("detuned", "B", -1)):
        even, odd = doc[band][1::2]
        for parity, interval in zip(("even", "odd"), (even, odd), strict=True):
            inside(interval, values[f"R_{side}_{parity}"][2])
        require(
            min(sign * k for k in even) * 1000 > 9 * unit
            and max(sign * k for k in odd) * 1000 < -7 * unit
            and min(sign * (e + o) for e, o in product(even, odd)) * 10000 > 13 * unit,
            "window contrast",
        )
    for parity in ("even", "odd"):
        require(
            max(map(abs, values["deficit_" + parity][:2])) < 1e-12,
            "independent leading deficits",
        )
    inside(doc["speed"], values["drift"][2])
    require(
        261 * unit < 10**6 * doc["speed"][0] <= 10**6 * doc["speed"][1] < 262 * unit,
        "twin slope",
    )


ONECUT = "820f531175b07b2a015b594ef82f2d6bffe4c7a6446071c325f90f78f72a2da2"
CUT = "conditional one-site read on a permanently free right exterior"
CUT_OBS = (
    "normalized A site power at +J, ticks 2n, plus sum minus reversal sum divided by t²"
)
CUT_FAST = CUT_OBS + ", J≤n≤2J"
CUT_SLOW = CUT_OBS + ", 20J/9≤n≤20J/7"
CUT_SUM = "combined >.0022"
CUT_LOW = "combined <−.0033"
CUT_FREE = "bounded normalized wave power, initially zero wave on a permanently free right exterior"
CUT_WINDOW = "site +J power summed for J/v_hi≤n≤J/v_lo, fixed 0<v_lo<v_hi≤1"


def onecut_check(doc, receipt):
    unit = doc["unit"]
    require(
        receipt["pins"] == {"tworeturns": TWIN} and receipt["unit"] == unit,
        "one-site frame",
    )
    for key, vs in (("carrier", [F(3 * unit, 5)]), ("detuned", doc["slow"])):
        e, o = doc[key][1::2]
        for row, (lo, hi) in zip(
            (e, o, [a + b for a, b in product(e, o)]), receipt[key], strict=True
        ):
            ratios = [F(k * unit, v) for k, v in product(row, vs)]
            require(
                min(ratios) // 1 == lo and -((-max(ratios)) // 1) == hi,
                "one-site outward rounding",
            )
    # Scale the impulse recurrence at walk n by 5**n. Superpose delayed
    # impulses only after evolving the two components on the same site.
    x = [1] + [0] * 42
    y = [0] * 43
    impulse = []
    for _ in range(41):
        impulse.append((x, y))
        x, y = (
            [0] + [a * l + b * r for l, r in zip(x[:-2], y[2:], strict=True)] + [0]
            for a, b in ((3, -4), (4, 3))
        )
    for seed, ctrl in zip(
        ([1], [0, 1], [1, 0, -1], [1, 1, 0, 2, -3]), receipt["controls"], strict=True
    ):
        wrong = 0
        for n in range(41):
            ys = [
                sum(
                    c * 5**d * impulse[n - d][1][j] for d, c in enumerate(seed[: n + 1])
                )
                for j in range(1, 13)
            ]
            wrong += sum(abs(a) != abs(b) for a, b in pairwise(ys))
        require(
            ctrl["input"] == seed
            and ctrl["checks"] == 902
            and ctrl["wrong_site_misses"] == wrong > 0,
            "one-site indexing",
        )


def onecut_limits(doc):
    """Interval price of raw time sums in the ordered limit only."""
    unit = doc["unit"]
    fast = F(3 * unit, 5)
    lo, hi = doc["slow"]
    require(
        unit * 35 < 100 * lo <= 100 * hi < 45 * unit and 2 * fast > unit,
        "speed window interiors",
    )
    bounds = {}
    for key, speeds in (("carrier", (fast,)), ("detuned", (lo, hi))):
        # Only rightward rows. Integrate each orthogonal class before summing.
        even, odd = doc[key][1::2]
        prices = [F(e + o, v) for e, o, v in product(even, odd, speeds)]
        bounds[key] = [min(prices), max(prices)]
    require(
        bounds["carrier"][0] > F(22, 10000) and bounds["detuned"][1] < -F(33, 10000),
        "time sum margins",
    )
    return {k: list(map(str, v)) for k, v in bounds.items()}


SCATTER = {
    "normscatter": "71d61954a9b4ee33641f0f6350d719bdf1d64111ff9c76bd76d6a6084f7460cf",
    "roughreset": "16ab07166a98c7b6daf4cff3ec5dfc18adc9aa23ded7456703d255b4e7601f64",
}
SCATTER_GRADE = "conditional analysis with finite algebra controls"


def check_scatter(root, reset):
    docs = {
        key: pinned(root / key / "audit.json", digest)
        for key, digest in SCATTER.items()
    }
    for doc in docs.values():
        for path, digest in doc["pins"].items():
            pinned(root / path, digest)
    for dep, digest in (("rootcount", COUNT), ("entrycost", ENTRY_COST)):
        pinned(root / dep / "audit.json", digest)
        docs["normscatter"].setdefault("graph_dependencies", {})[dep] = digest
    norm, rough = docs["normscatter"], docs["roughreset"]
    require(F(norm["gap"]) == 2 * (2 * F(4, 5) ** 2 - 1) > 0, "restored frequency gap")
    for n, price, total in norm["prefix"]:
        require(n * F(price) == total == 1, "small square norm alone loses prefix")
    x, y, z, _ = reset["gram"]
    require(
        list(map(F, rough["weights"]))
        == [F(v, reset["unit"]) for v in (x[0] + z[0], y[0] + z[0], -2 * z[1])],
        "helper mixture",
    )
    for dim, counts in rough["labels"].items():
        for k, count in enumerate(counts, 1):
            require(
                count
                == sum(
                    2**i * comb(int(dim), i) * comb(k, i)
                    for i in range(1, int(dim) + 1)
                ),
                "nonconstant frequency labels",
            )
    for alpha, k in rough["orders"].items():
        require(k * F(alpha) <= 2 < (k + 1) * F(alpha), "reading remainder")
    return docs


def scatter_cases():
    exterior = (
        BASE
        + ", phase zero, fixed nominal medium, all small exterior ℓ² signals beyond fixed clearance on both arms and rails, signed tube and clipped exterior, initial powers unrestricted"
    )
    yield (
        "normscatter_graph",
        "local smooth codimension two",
        exterior,
        "uninterrupted forward registration, changed terminal clock allowed",
        "return after leaving the tube",
    )
    yield (
        "normscatter_return",
        "local smooth codimension four",
        exterior,
        "uninterrupted registration and settlement to identical nominal clock",
        "initial total powers also fixed",
    )
    yield (
        "normscatter_map",
        "smooth selected scattering map with common small spatial norm radius",
        BASE + ", incoming flux norm squared ∫|e|²/w, w=2v/(1+v), strict clock guards",
        "whole-history outgoing free profile",
        "small unweighted temporal arrival norm only",
    )
    yield (
        "normscatter_delay",
        "exact tuned finite launches approaching regular bilateral resets at fixed aligned sections",
        BASE
        + ", fixed clearance and bank, small smooth compact-band family transverse to both terminal power conditions",
        "delay chosen after profile, unrestricted finite aperture",
        "uniform finite delay or untuned launch",
    )
    yield (
        "roughreset_weights",
        "one fixed signed row of two class weights at both ends for every sufficiently small free profile",
        BASE
        + ", local Hölder exponent >0, conserved on all small regular exact resets, mixed increments vanish for ordered separated velocity groups including same wing",
        "remote increment at fixed small strength under free eight-walk strobes",
        "opposite-wing separation alone or merely continuous reading",
    )


def cases():
    for name, key, prep, obs, _ in scatter_cases():
        yield name, key, prep, obs, SCATTER_GRADE, True
    yield from oneflash.cases(TWIN_PREP)
    yield "onecut_fast", CUT_SUM, TWIN_PREP, CUT_FAST, CUT, True
    yield "onecut_slow", CUT_LOW, TWIN_PREP, CUT_SLOW, CUT, True
    yield (
        "onecut_raw",
        "limit integrates 1/v against outgoing power in window",
        CUT_FREE,
        CUT_WINDOW,
        CUT,
        True,
    )
    yield (
        "onecut_weight",
        "limit equals outgoing power in window",
        CUT_FREE,
        CUT_WINDOW + ", weight J/n",
        CUT,
        True,
    )
    yield (
        "onecut_sparse",
        "every o(J) sample subset has vanishing raw total",
        CUT_FREE,
        CUT_WINDOW,
        CUT,
        True,
    )
    yield (
        "twin_return",
        "same initial site powers, both settle to nominal and export identical totals per class",
        TWIN_PREP,
        OBS,
        TWIN_GRADE,
        True,
    )
    yield "twin_fast", UP, TWIN_PREP, FAST, TWIN_GRADE, True
    yield "twin_slow", DOWN, TWIN_PREP, SLOW, TWIN_GRADE, True
    yield (
        "twin_same",
        "identical class exports force identical speed windows",
        TWIN_PREP,
        FAST,
        TWIN_GRADE,
        False,
    )
    yield "twin_slope", DELTA, TWIN_PREP, DRIFT_OBS, TWIN_GRADE, True
    yield "twin_echo", TWIN_NULL, TWIN_READ, INNER, READ_GRADE, True
    for label, key, obs, grade in law_cases():
        yield "resetlaw_" + label, key, FAMILY, obs, grade, True
    yield "reset_clock", RETURN, RESET_PREP, OBS, RESET_GRADE, True
    yield "reset_reverse", REVERSE, RESET_PREP, OBS, RESET_GRADE, True
    yield "reset_slope", RESET_SHIFT, RESET_U, DRIFT_OBS, DRIFT_GRADE, True
    yield "reset_affine", AFFINE, RESET_U, DRIFT_OBS, DRIFT_GRADE, False
    yield "reset_echo", RESET_PORT, RESET_READ, INNER, READ_GRADE, True
    yield "drift_change", SHIFT, DRIFT_PREP, DRIFT_OBS, DRIFT_GRADE, True
    yield "drift_affine", AFFINE, DRIFT_PREP, DRIFT_OBS, DRIFT_GRADE, False
    yield "balanced_net", NEUTRAL, BAL_PREP, OBS, BAL_GRADE, True
    yield "balanced_export", EXPORT, BAL_PREP, OBS, BAL_GRADE, True
    yield (
        "balanced_pin",
        "net neutrality forces both settled class powers unchanged",
        BAL_PREP,
        OBS,
        BAL_GRADE,
        False,
    )
    yield "balanced_port", PORT, BAL_READ, INNER, READ_GRADE, True
    yield "firstecho_sign", READ_SIGN, READ_PREP, INNER, READ_GRADE, True
    yield (
        "firstecho_null",
        "matched initial power data force equal first echoes",
        READ_PREP,
        INNER,
        READ_GRADE,
        False,
    )
    for key, claim, value in (
        ("core", CORE, True),
        ("sign", SIGN, True),
        ("free", FREE, True),
        ("unique", "matched initial power data determine settled class totals", False),
    ):
        yield "lasting_" + key, claim, PREP, OBS, GRADE, value
    yield (
        "remote_direct",
        "inner transmission matches 1−R at measured H within 2e−47 in Decimal55",
        CONTROL,
        INNER,
        REMOTE,
        True,
    )
    yield (
        "remote_order",
        "binary64 outer subtraction orders both sides correctly at all four n",
        CONTROL,
        "±20 vs quiet",
        REMOTE,
        False,
    )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    local = ROOT / "work/geodesic_lab/natural"
    doc = pinned(root / "lasting/audit.json", LIMIT)
    limits(
        doc,
        pinned(root / "hiddeninlet/audit.json", INLET),
        pinned(root / "writewave/audit.json", WAVE),
    )
    raw = pinned(local / "remote_read.json", RAW)
    precise = pinned(local / "remote_precision.json", PRECISE)
    remote_check(raw, precise)
    echo = pinned(root / "firstecho/audit.json", ECHO)
    echo_check(echo, pinned(local / "echo_stock.json", DC))
    balance = pinned(root / "balancedwrite/audit.json", BALANCE)
    balance_check(balance, doc, pinned(local / "echo_stock.json", DC))
    drift = pinned(root / "balanceddrift/audit.json", DRIFT)
    drift_check(drift, balance, doc, pinned(root / "writewave/audit.json", WAVE))
    reset = pinned(root / "sameclock/audit.json", RESET)
    reset_check(reset, pinned(root / "writewave/audit.json", WAVE), doc)
    independent = pinned(local / "free_alias.json", ALIAS)
    calibration_check(reset, independent)
    hashes["free_alias"] = ALIAS
    twin = pinned(root / "tworeturns/audit.json", TWIN)
    twin_check(twin, pinned(local / "reset_two.json", TWIN_CHECK))
    onecut_check(twin, pinned(root / "onecut/audit.json", ONECUT))
    flash = pinned(root / "oneflash/audit.json", oneflash.PIN)
    oneflash.check(flash, ONECUT)
    travel = pinned(root / "flashtravel/audit.json", oneflash.TRAVEL)
    oneflash.travel_check(travel, ONECUT, flash)
    hashes["flashtravel"] = oneflash.TRAVEL
    hashes["oneflash"] = oneflash.PIN
    hashes.update(tworeturns=TWIN, reset_two=TWIN_CHECK, onecut=ONECUT)
    scatter = check_scatter(root, reset)
    hashes.update(SCATTER)
    hashes["sameclock"] = RESET
    hashes["balanceddrift"] = DRIFT
    hashes.update(lasting=LIMIT, remote_read=RAW, firstecho=ECHO, balancedwrite=BALANCE)
    for name, key, prep, obs, grade, value in cases():
        if grade == SCATTER_GRADE:
            source = name.split("_")[0]
            time = (
                "fixed aligned sections for delay transfer"
                if name == "normscatter_delay"
                else "bilateral asymptotes"
            )
            if name in ("normscatter_graph", "normscatter_return"):
                time = "from launch through all forward blocks"
            data = dict(
                scatter[source],
                scope="Strict nominal guards. No forward basin, uniform aperture, other timing, or unrestricted conservation claim. Arithmetic controls only.",
            )
        elif name.startswith("travel_"):
            source = "flashtravel"
            time = "through tick 2(n+1+floor(J/100)) only"
            data = dict(
                travel,
                scope="Selected sweep subset only. Calibrated power contrast decays in guaranteed scale. No noise floor, later settlement or tuned native launch.",
            )
        elif name.startswith("flash_"):
            source = "oneflash"
            time = "launch through 2n+3 only, J grows at fixed writers"
            data = dict(
                flash,
                scope="Prepared pulses on separate histories. Unmarked settlement only. Local row controls do not demonstrate an entire tuned launch, durable memory or a detector choosing settings.",
            )
        elif name.startswith("onecut_"):
            source = "onecut"
            time = "J→∞ at fixed history, twin limits then D then filter order"
            data = {
                "scope": "Onecut temporal Parseval on positive velocities. Sparse subsets have vanishing raw total. In each twin trial the nominal exponential tail costs o(1). No finite J, late unbounded n/J or detector precision guarantee."
            }
            if prep == TWIN_PREP:
                data.update(bounds=onecut_limits(twin), independent=TWIN_CHECK)
        elif name.startswith("twin_"):
            source = "tworeturns"
            time = (
                "first contact only, delay tends to infinity"
                if grade == READ_GRADE
                else "late walks at fixed write, boxes then D then filter order"
            )
            data = dict(
                twin,
                independent=TWIN_CHECK,
                scope="Registration and exact resets use the nonlinear existence argument. Numerical values check limiting coefficients only. No finite delay equality, effective distance, native preparation or mechanical impulse.",
            )
        elif name.startswith("resetlaw_"):
            source = "sameclock"
            time = "eight-walk section, " + grade
            data = {
                "alias": reset["alias"],
                "independent": ALIAS,
                "weights": reset["weights"],
                "basis": reset["basis"],
                "pins": reset["pins"],
                "scope": "Conditional resetlaw. Arithmetic checks rank and completion inputs only. C¹,¹ weights may depend on strength subsequence. C² gives fixed weights on remote free tests. No general convergence, nearby-clock law or finite pulse inference.",
            }
        elif name.startswith("reset_"):
            source = "sameclock"
            time = {
                DRIFT_GRADE: "0 to 8 floor(D/24) versus asymptotic slope per walk",
                RESET_GRADE: "unprobed local settlement, boxes D then N",
                READ_GRADE: "first contact only, n tends to infinity before D then N",
            }[grade]
            data = dict(
                reset,
                scope="Only u resets. The clock returns locally while free exports persist. No finite echo equality, reversed drift bound, post-read fate or general classification inferred.",
            )
        elif grade == DRIFT_GRADE:
            source = "balanceddrift"
            time = "chord from 0 to 8 floor(D/24) walks versus n→∞ at each fixed launch"
            data = dict(
                drift,
                scope="Boxes describe iterated limits. Strict interval for sufficiently large fixed N then D. Return power excludes the initial companion. No impulse or clock translation inferred.",
            )
        elif name.startswith("balanced_"):
            source = "balancedwrite"
            time = (
                "first contact only, n then D then N"
                if grade == READ_GRADE
                else "unprobed settlement, limits D then N"
            )
            data = dict(
                balance,
                independent=DC,
                scope="Exact neutrality follows from joint degree, not from the interval containing one. The bilateral stock functional is physical only at causal zeros. No exact finite overlap, post-read settlement or noise guarantee.",
            )
        elif grade == READ_GRADE:
            source = "firstecho"
            time = "B power at 2n+2 relative to tip power two ticks earlier"
            data = dict(
                echo,
                independent=DC,
                scope="Separate launch per n. Unprobed settlement determines first contact only. Absolute contrast decays. No post-read persistence or binary64 guarantee.",
            )
        elif grade == REMOTE:
            source = "remote_read"
            time = "2n+2 native ticks"
            data = {
                "precision": PRECISE,
                "rows": raw,
                "scope": "Rounded base only. No writer. At n=16 binary64 inner error exceeds side gap despite correct ordering.",
            }
        else:
            source = "lasting"
            time = "local settlement and strong free asymptotes, D then N for boxes"
            data = dict(
                doc,
                scope="Exact tuned pair, no effective D or N. Boxes are iterated limits. Mechanical momentum, robustness and autonomous preparation unresolved.",
            )
        add(source, RULE, prep, obs, time, key, value, data, grade=grade, fact_id=name)


def review(check):
    rows = {
        name: check(RULE, key, obs=obs, prep=prep, grade=grade)
        for name, key, prep, obs, grade, _ in cases()
    }
    for name, key, _, obs, bad in scatter_cases():
        rows["lasting_" + name] = check(
            RULE, key, prep=bad, obs=obs, grade=SCATTER_GRADE
        )
    for label, key, prep, obs, grade in (
        *oneflash.controls(TWIN_PREP),
        ("cut_weight", CUT_SUM, TWIN_PREP, CUT_FAST + ", weight J/n", CUT),
        ("cut_order", CUT_SUM, TWIN_PREP, "fixed J, growing D", CUT),
        ("cut_interference", CUT_SUM, TWIN_PREP, "squared waveform difference", CUT),
        (
            "cut_late",
            "limit equals outgoing power in window",
            CUT_FREE,
            "unbounded n/J",
            CUT,
        ),
        ("twins_swap", UP, TWIN_PREP, SLOW, TWIN_GRADE),
        ("twins_fixed", DELTA, TWIN_PREP, "fixed finite slope", TWIN_GRADE),
        ("twins_probe", DELTA, TWIN_READ, DRIFT_OBS, TWIN_GRADE),
        ("twins_echo", TWIN_NULL, TWIN_READ, "finite equality", READ_GRADE),
        ("pulse", CLASS, RESET_U, CAL, ORDER),
        ("independent_only", CLASS, "uncorrelated auxiliary presets only", CAL, ORDER),
        ("two_readers", CLASS, FAMILY, "separate quadratic calibrations", ORDER),
        ("opposite", CLASS, FAMILY, "C² opposite-wing separation only", EXACT),
        ("convergence", CLASS, FAMILY, MICRO + ", local C¹,¹, t² scale", EXACT),
        (
            "linear",
            CLASS,
            FAMILY,
            MICRO + ", local Lipschitz, t scale",
            "iterated limit, remote first",
        ),
        (
            "reverse_drift",
            RESET_SHIFT,
            RESET_PREP + ", reversal only",
            DRIFT_OBS,
            DRIFT_GRADE,
        ),
        (
            "exact_echo",
            RESET_PORT,
            RESET_READ,
            "exact finite delay equality",
            READ_GRADE,
        ),
        ("closed", RETURN, RESET_PREP, "global state recurrence", RESET_GRADE),
        (
            "universal",
            "all quadratic readings are class weights",
            RESET_PREP,
            OBS,
            RESET_GRADE,
        ),
        ("impulse", SHIFT, DRIFT_PREP, "mechanical impulse", DRIFT_GRADE),
        ("short", SHIFT, DRIFT_PREP, "finite late chord", DRIFT_GRADE),
        ("reader", SHIFT, BAL_READ, DRIFT_OBS, DRIFT_GRADE),
        ("fifth", NEUTRAL, "zero bilateral stock alone", OBS, BAL_GRADE),
        ("rounded", NEUTRAL, "rounded limiting overlap", OBS, BAL_GRADE),
        ("probed", NEUTRAL, BAL_READ, OBS, BAL_GRADE),
        ("late", PORT, BAL_READ, "repeated reading", READ_GRADE),
        ("after", READ_SIGN, READ_PREP, "after repeated readout", READ_GRADE),
        ("noise", READ_SIGN, READ_PREP, INNER, "finite-noise experimental guarantee"),
        ("finite", SIGN, "specific finite D,N", OBS, GRADE),
        ("recoil", FREE, PREP, "mechanical momentum", GRADE),
        ("generic", CORE, "arbitrary launch", OBS, GRADE),
        (
            "written",
            "inner transmission matches 1−R at measured H within 2e−47 in Decimal55",
            PREP,
            INNER,
            REMOTE,
        ),
    ):
        rows["lasting_" + label] = check(RULE, key, obs=obs, prep=prep, grade=grade)
    return rows
