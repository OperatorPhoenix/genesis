"""Threshold population criteria and separate compact preparation controls."""

from fractions import Fraction as F
from math import pi, sqrt

from .fabric_freeze import pinned
from .stock_filter import require

MARGIN = "341c240b8e5e161649ba647bfac52ba9dd4726d22f2ff59f4e59db450c837aff"
PRICE = "b18dba97514ceadb81a23fe2e3a405f6752bf33b52076aaa1e502b9b7455a2d4"
RAW = "da9249022befdbdb4adaf028558e5bb855ca5b90371d88a569a7d49a503664e2"
PASSIVE = "passive disk, additive planar signal before any feedback"
PREP = "fixed population |F|≤1, s=(1−|F|)/ε, scaled measures ε⁻² on [0,∞) × circle"
OBS = "strict threshold |F+εz|>1 for every z"
LAW = "D/ε²→C|z|² iff vaguely precompact and every tangent 2s ds ν with ν antipodal and second moment 2CI"
EDGE = "nonzero isotropic aperture response, P coisometric, B perpendicular to increment space L, squared norm ≤M"
BOUND = "M≥tr((I−PΠ_LPᵀ)⁻¹)/2, singular excludes isotropy"
COMPACT = "paired equal increments at ±1 and ±5 with opposite background replicas, distant spares and separate 1/16 reader"
SIX = (
    COMPACT + ", six normalized independent cosine coordinates, spatial limit then ε↓0"
)
FOUR = (
    COMPACT
    + ", product of four cosines with balanced diagonal signs, spatial limit then ε↓0"
)
SIXLAW = "central h3 leading coefficient 5/(8π²) times l²+r²"
READ = "central h3 strict hits"
FINITE = "saved binary64 native controls"
WEAK = "conditional analytic"


def audit(doc, cost, bath_pin):
    require(doc["pin"] == bath_pin and cost["pin"] == MARGIN, "margin dependencies")
    for row in doc["rows"]:
        a, b, h = row["ray"]
        require(
            a * a + b * b == h * h
            and sum(max(0, F(x, h) - F(4, 5)) ** 2 for x in (a, b, -a, -b))
            == F(row["detuned"]),
            "attenuated frame",
        )
    require(len({r["detuned"] for r in doc["rows"]}) > 1, "different angular responses")
    # Project out the two equal-increment directions before reading the first two entries.
    axes = ((1, 0, 1, 0), (0, 1, 0, 1))
    H = [
        [int(i == j) - sum(F(v[i] * v[j], 2) for v in axes) for j in range(2)]
        for i in range(2)
    ]
    a, b = H[0]
    c, d = H[1]
    require((a + d) / (2 * (a * d - b * c)) == F(cost["price"]) == 2, "reserve price")
    x, y = map(F, cost["reader"])
    require(
        (x, y) == (F(9, 100), F(3, 25)) and 4 * x * y == F(cost["height_to_right"]),
        "reader slope",
    )
    z = 1 / sqrt(2) + 0.001
    for key, value in {
        "post_bound": 1.4 * z,
        "field_cap": (2 * z * z - 1) * 2**-20,
        "product_count": 1 / (2 * pi * pi),
        "symmetric_count": (2 * 3 / 8 + 2 / 4) / (2 * pi * pi),
    }.items():
        lo, hi = cost[key]
        require(lo <= value * cost["unit"] <= hi, key)


def check_rows(raw):
    summary = []
    for eps in (0.001, 0.0001, 0.05):
        rows = [w for w in raw["rows"] if w["eps"] == eps]
        require(
            len(rows) == 90
            and all(
                w["guard"] > 0
                and w["max_stock_error"] < 1e-12
                and abs(w["p"] - w["predicted"]) < 5e-14
                for w in rows
            ),
            "short native controls",
        )
        hits = sum(w["expected"] > 0 for w in rows)
        leaks = sum(w["expected"] == 0 and w["h"] > 0 for w in rows)
        increases = sum(w["delta"] > 0 for w in rows)
        extra = sum((t, j) != (3, 0) for w in rows for t, j, _ in w["events"])
        require(
            (hits, leaks, increases, extra)
            == (26, 1, 18 if eps == 0.0001 else 26, 18 if eps == 0.05 else 0),
            "retain ties and stress failures",
        )
        summary.append(
            {
                "eps": eps,
                "hits": hits,
                "leaks": leaks,
                "increases": increases,
                "extra": extra,
            }
        )
    return {"rows": summary, "raw": RAW}


SHELL = "ae9af0072b358079dbb85bd27701f5382221889136e3dd16ffcfe4ad78c43e06"
REGULAR = (
    EDGE
    + ", density continuous and strictly positive on the full sphere or closed ball in K perpendicular to L"
)
DIM = "necessarily M PΠ_KPᵀ=I, k=6 sphere or k=4 ball"
GUARD = (
    COMPACT + ", ‖(v,w)‖≤1, ε∈[0,.001], |l|,|r|≤1, all trials including earlier hits"
)
UNIFORM = GUARD + ", uniform six-coordinate sphere or four-coordinate ball"
CENTRAL = "h3(0)=τ max(0,‖v+ε(l,r)‖²−1)"
CUBIC = "same projected density 2(1−r²)/π, count t²−4t³/(3π)+O(t⁵) for t=ε‖(l,r)‖"


def shell_check(shell):
    require(
        shell["pin"] == PRICE and shell["odd_divisor"] == "pi", "shell dependencies"
    )
    powers = shell["sphere_ball_exponent"]
    require(
        powers == [[k, k - 2, str(F(k - 2, 2))] for k in range(4, 33)], "radial powers"
    )
    # Positive half-circle moments, removing the factor 1/π on odd powers.
    terms = [4 * F(1, 4), 4 * (1 - 2 * F(2, 3)), F(1, 2) - 8 * F(1, 4) + 8 * F(3, 16)]
    require(
        shell["terms"] == {str(i): str(t) for i, t in enumerate(terms, 2)},
        "shell expansion",
    )
    lo, hi = shell["cubic"]
    require(lo <= shell["unit"] * float(terms[1]) / pi <= hi, "cubic price")
    # A1 is dark. Even two maximal h1 neighbors cannot push h2 above shrink.
    require(2 * ((1 + F(1, 1000)) ** 2 - 1) < F(16, 11), "early field clipping")


TURN = "660236a04235b7b4356bcc8f16368a2e2e802442963bc04a1fec6684c8bcae60"
ROTATED = "65a7de621e0185937c44cb79481c39ae18bffd2e223a5f1a3c85825de9a8e58c"
ROT = (
    COMPACT
    + ", diagonal c(1,σ)/√2, |c|,|l|,|r|≤1, ε=1e−5, rotate combined A at ±1 only by common θ, |θ|≤.01"
)
DARK = "θ=.006 always clips h3(0)"
PANEL = ROT + ", c=l=r=1, seven saved launches"


def turn_check(doc, raw):
    require(
        doc["pin"] == PRICE and doc["peak_squared"][1] < doc["scale"] == 2**128,
        "turn dependencies",
    )
    e = F(1, 100000)
    require(3 * e + 2 * e**2 < F(6, 1000) ** 2, "uniform dark angle")
    cases = {(w["sigma"], w["theta"]): w for w in raw["rows"]}
    require(len(cases) == 7 and len(doc["rows"]) == 6, "turn panel")
    for row in doc["rows"]:
        w = cases[row["sigma"], float(F(row["angle"]))]
        lo, hi = row["unclipped"]
        require(
            (lo > 0 if row["active"] else hi < 0) and (w["h"] > 0) == row["active"],
            "threshold classification",
        )
    require(cases[-1, 0.006]["h"] == 0, "extra dark control")
    for (sig, theta), w in cases.items():
        ref = cases[sig, 0]
        require(
            w["eps"] == 1e-5
            and w["l"] == w["r"] == w["c"] == 1
            and w["guard"] > 0
            and w["site_error"] < 4e-14
            and w["max_stock_error"] < 9e-13,
            "matched stock",
        )
        require(
            w["events"] == ([[3, 0, w["h"]]] if w["h"] else [])
            and abs(w["h"] - w["expected"]) < 2e-17,
            "sole event",
        )
        require(
            abs(w["q"]) < 5e-14 and (abs(w["leak"][0]) > 1e-6) == bool(theta),
            "opposite parity",
        )
        require(
            (w["p"] == ref["p"]) == (sig < 0 or theta == 0)
            and abs(w["p"] - w["predicted"]) < 6e-14,
            "retain reader ties",
        )


def claims(rule):
    yield "turn_clip", rule, ROT, READ, DARK, WEAK
    yield "turn_height", rule, ROT, READ, "τ max(0,cos²θ ‖c(1,σ)/√2+ε(l,r)‖²−1)", WEAK
    yield (
        "turn_binary",
        rule,
        PANEL,
        "h3 and B5(+1) power",
        "seven h3 classifications agree, all four σ− reader powers tie",
        FINITE,
    )
    yield "shell_dimension", PASSIVE, REGULAR, "necessary dimension", DIM, WEAK
    yield (
        "shell_aperture",
        PASSIVE,
        REGULAR + ", earlier passive q sites jointly isometric on K",
        "aperture",
        "kM≤2q and no single-site unit direction in K at that frame",
        WEAK,
    )
    yield "shell_center", rule, GUARD, READ, CENTRAL, WEAK
    yield "shell_cubic", rule, UNIFORM, READ, CUBIC, WEAK
    yield (
        "shell_stock",
        rule,
        UNIFORM,
        "background power only",
        "sphere constant M=2, ball mean 2M/3",
        WEAK,
    )
    yield "margin_law", PASSIVE, PREP, OBS, LAW, WEAK
    yield (
        "margin_detune",
        PASSIVE,
        PREP + ", given tangent, attenuation 1−εb with b≥0",
        "subsequence limit",
        "integral of (e·z−b)₊² against ν",
        WEAK,
    )
    yield "price_min", PASSIVE, EDGE, "shared stock", BOUND, WEAK
    yield (
        "price_four",
        rule,
        FOUR,
        READ,
        "coefficient 1/(2π²) times l²+r², odd background stock 2",
        WEAK,
    )
    yield "price_six", rule, SIX, READ, SIXLAW, WEAK
    yield (
        "price_native",
        rule,
        COMPACT + ", five fixed four-angle settings, all signed and zero arms",
        "five native ticks",
        "8 true reader ties at .0001 and 18 extra events at .05",
        FINITE,
    )


def register(add, hashes, root, local, bath_pin, rule):
    doc = pinned(root / "marginlaw/audit.json", MARGIN)
    cost = pinned(root / "reserveprice/audit.json", PRICE)
    audit(doc, cost, bath_pin)
    shell = pinned(root / "stockshell/audit.json", SHELL)
    shell_check(shell)
    hashes["stockshell"] = SHELL
    turn = pinned(root / "turnmargin/audit.json", TURN)
    rotated = pinned(local / "compact_turn.json", ROTATED)
    turn_check(turn, rotated)
    hashes.update(turnmargin=TURN, compact_turn=ROTATED)
    controls = check_rows(pinned(local / "compact_stock.json", RAW))
    hashes.update(marginlaw=MARGIN, reserveprice=PRICE, compact_stock=RAW)
    for name, wiring, prep, obs, key, grade in claims(rule):
        src, data, time = (
            ("compact_stock", controls, "0..5")
            if grade == FINITE
            else (
                ("marginlaw", doc, "first read")
                if name.startswith("margin_")
                else ("reserveprice", cost, "first aperture or central tick 3")
            )
        )
        if name.startswith("turn_"):
            src, data, time = (
                ("compact_turn", rotated, "0..5")
                if grade == FINITE
                else ("turnmargin", turn, "central tick 3")
            )
        elif name.startswith("shell_"):
            src, data, time = (
                "stockshell",
                shell,
                ("central tick 3" if wiring == rule else "passive aperture"),
            )
        add(
            src,
            wiring,
            prep,
            obs,
            time,
            key,
            True,
            dict(
                data,
                scope="Analytic laws use prepared measures. Six-angle h1 axis events are negligible at leading order only. Integer and native checks do not certify general limits.",
            ),
            grade=grade,
            fact_id=name,
        )


def review(check, rule):
    rows = {
        name: check(w, key, prep=p, obs=o, grade=g)
        for name, w, p, o, key, g in claims(rule)
    }
    for name, w, p, o, key in [
        ("turn_stronger", rule, ROT.replace("1e−5", ".001"), READ, DARK),
        ("turn_fixed", rule, ROT, READ, "site powers fix event status"),
        ("shell_cosine", rule, SIX, READ, CUBIC),
        ("shell_censored", rule, UNIFORM, "h1-free trials only", CUBIC),
        ("shell_weak", PASSIVE, EDGE, "necessary dimension", DIM),
        ("shell_early", rule, GUARD, READ, "all h1 vanish"),
        ("margin_zero", PASSIVE, PREP.replace("[0,∞)", "(0,∞)"), OBS, LAW),
        ("margin_unique", PASSIVE, PREP, OBS, "unique angular law"),
        (
            "price_unrestricted",
            PASSIVE,
            "arbitrary coupled increment and background",
            "shared stock",
            BOUND,
        ),
        ("price_noearly", rule, SIX, READ, "no h1 events"),
        ("price_swap", rule, FOUR, READ, SIXLAW),
    ]:
        rows[name] = check(w, key, prep=p, obs=o, grade=WEAK)
    return rows
