"""Small-stock scattering and distinct finite and asymptotic interception tests."""

from fractions import Fraction as F

from .fabric_freeze import pinned
from .stock_filter import require

GRAM = "adc823dcb1322592db64988cedb622cea0635f5106a5522a1e01d83b6eb756e0"
CLEAR = "3ad976becf4d3f620bc8439fb7873dc894a45443897c3b068779ea7942744a94"
INVERSE = "65567f35952318711e622e9152238c21296087724fd7af73b87cf996a461aac7"
FOCUS = "20413c5eb5a5f2cffc21f3dd01b2731bb9ce52ec6dae20be9ca27257ccbd6cd2"
REPLAY = "373e8280ceb7c255ade2735f765bf59f5d7f01d1f16425ad3b0ff11a2a2d8efc"
RULE = "synchronized negative Product23, infinite paired line"
SMALL = "combined normalized A+B squared norm ≤.00004, synchronized radii [.1,.15], h in [0,1]"
COMMON = SMALL + ", same initial radii and field throughout the closed wave ball"
PREP = "quiet, empty B, A=ρ[W^−n δ₀1.02d + W^−(n+1) δ₀.9Jd], d=(3,−1)/√10"
TRIM = PREP + ", remove |j|≤floor(√n) from both without rescaling"
ARMS = "full trigger, left trigger sign reversal, each trigger half and reader alone"
ACTIVE = "at most 14468 field-active ticks after the first 50"
MAP = "onto closed ball with Lip(Out−I)<.64"
SOLE = "full alone fires once at (2n+1,0), all four controls silent"
MISSING = "all three trimmed full launches fail to fire"
LAW = "analytic with directed bounds"
LATE = "all sufficiently large odd n"
SAVED = "open walk through n+600, native focus only at ticks 2n−6..2n+6"


def verify_prices(g, c, i):
    require(
        c["pin"] == GRAM and i["pin"] == CLEAR and len(g["rows"]) == 36000,
        "clear chain",
    )
    unit = g["unit"]
    excess = sum(max(0, 20 * h - 3 * unit) for _, h in g["rows"])
    require(1 + F(excess, 10 * unit) == F(c["K"]) < 250, "impulse price")
    require(
        len(c["warm"]) == 51
        and F(c["field_sum"]) < F(".01")
        and F(c["active"]) < 14469,
        "active count",
    )
    n = F(".00004")
    cap = n * F("1.02") ** 2
    count = (F(".0001") + F(".136") * 250 * cap) / (
        F(1, 2**20) - F(".136") * F(".15") * cap
    )
    require(count <= F(c["active"]) and 250 + F(".15") * count < 2425, "afterglow")
    e = F(i["variation"])
    require(
        e < F(".39") and F(i["lip"]) < F(".64") and e / (1 - e) < F(".64"), "map price"
    )


def verify_focus(g, f):
    require(f["pin"] == CLEAR, "focus chain")
    require(max(x[1] for x in g["rows"][439:]) * 100 < 24 * g["unit"], "late impulse")
    scale = f["scale"]
    err = F(f["remainder"][1] + 20, scale)
    coeff = f["filter"]
    # Squared residual from the unit sign transform and outward intervals.
    residual = 1 + sum(
        F(v, 10**6) ** 2 - 2 * F(v * (lo if v >= 0 else hi), 10**6 * scale)
        for v, (lo, hi) in zip(coeff, f["coeffs"], strict=True)
    )
    require(residual <= err**2, "sign projection")
    require(F(sum(map(abs, coeff)), 10**6) * F(".24") + err < F(50, 51), "late silence")
    for inverse in (False, True):
        x, y = coeff, [3 * v for v in coeff]
        den = 10 * 10**12
        for _ in range(440):
            peak = max(u * u + v * v for u, v in zip(x, y, strict=True))
            require(F(peak, den) < (F(50, 51) - err) ** 2, "finite silence")
            if inverse:
                x, y = (
                    [3 * u + 4 * v for u, v in zip(x, y, strict=True)] + [0],
                    [0] + [3 * v - 4 * u for u, v in zip(x, y, strict=True)],
                )
            else:
                pairs = list(zip([0] + x, y + [0], strict=True))
                x, y = (
                    [3 * u - 4 * v for u, v in pairs],
                    [4 * u + 3 * v for u, v in pairs],
                )
            den *= 25


def verify_panel(data):
    rows = {(w["n"], w["cut"], w["mode"]): w for w in data["rows"]}
    require(len(rows) == len(data["rows"]) == 30, "full roster")
    for n in (31, 127, 511):
        for cut in (False, True):
            ref = rows[n, cut, "quiet"]["native"]["power"]
            for mode in ("full", "flip", "quiet", "L", "R"):
                w = rows[n, cut, mode]
                hit = not cut and mode == "full"
                native = w["native"]
                require(
                    [(t, j) for t, j, h in w["events"]]
                    == ([(2 * n + 1, 0)] if hit else []),
                    "open events",
                )
                require(
                    [(t, j) for t, j, h in native["events"]]
                    == ([(1, 0)] if hit else []),
                    "native events",
                )
                require(
                    native["guard"] > 0
                    and abs(native["power"] - w["power"]) < 1e-12
                    and (native["power"] > ref if hit else native["power"] == ref),
                    "reader",
                )
            require(
                rows[n, cut, "full"]["stocks"] == rows[n, cut, "flip"]["stocks"],
                "power matched",
            )
    return data


LAST = "c2a1582bf10c62a5337943bd54e2aa84a09a85e0cdd205d4d1687ec0dbab53c9"
WEDGE = "both normalized wave stocks combined, synchronized radii [.1,.15], h in [0,1]"
CAP = WEDGE + ", N≤1.02ρ²"
CRIT = WEDGE + ", N=ρ²"
EVENTS = "strictly positive field ticks >100"
TWO = "at most two ticks, each at one site, spacing two if both occur"
UNBOUNDED = "no uniform deadline, maximal height tends to zero"
QUIET = "equilibrium radii and h=0, N=ρ²"
START = "homogeneous .15 radii, h=0, ρ²≤N≤1.02ρ², inverse free focus at t≥100, A start for even t and B for odd t"


def verify_last(doc, g):
    require(doc["pin"] == CLEAR and doc["scale"] == 10**18, "last tick dependencies")
    tau = F(1, 2**20)
    C = F(16, 11)

    def gain(r):
        return 16 * r * r / (C + 32 * (F("1.2") * r - tau) ** 2)

    for idx, r in enumerate((F(".14165348543021"), F(".14165348543020"))):
        s = 40 * r * r / (C + 152 * (F("1.2") * r - tau) ** 2)
        delta = 10 * s / (C + 50 * (F("1.2") * s - tau)) - r
        require(delta * (2 * idx - 1) > 0, "equilibrium bracket")
        value = tau / gain(r) * doc["scale"]
        require(doc["critical"][0] <= value <= doc["critical"][1], "critical power")
    q, alpha = F(".845"), F(".136")
    stock = F(doc["max_power"])
    h = F(doc["H49"])
    require(
        F("1.02") * tau / gain(r) <= stock < F(".00004")
        and gain(F(".15")) * stock * F(".9") < tau,
        "focus shoulders",
    )
    require(
        F(".0001") * q**49 + (alpha * stock - tau) / (1 - q) <= h
        and q * q * h + alpha * stock < (1 + q) * tau,
        "adjacent hits",
    )
    # Start at the first hit. Only the second sample pays the .02 perturbation.
    a = F(".986")
    require(
        a * a * alpha * stock < tau
        and a * a + (a - F(".02")) ** 2 == F(doc["gram_floor"]) > F("1.9"),
        "separated hits",
    )
    require(
        10 * max(v for _, v in g["rows"][1:]) < 9 * g["unit"], "walk gap at least two"
    )


FAR = "ded83c171c5e53b597f6d385458552b478993fb2e315c92372e50a4f53f1d218"
FOLLOW = "fa6db8c67967ace978db7d9810931bd22d58580acfa8e88845b99eb880282d79"
DISTANT = TRIM + ", n=4095"
EARLIER = TRIM + ", n in {31,127,511}"
ALLTIME = "exact preparations, all forward ticks, directed bounds"
LOCAL = "follow-up through walk 4695, native only at ticks 8184..8196"
READER = "reader power change at tick 8193 site +1 in ρ² units"
BAND = "inside [11707889,11707890] × 10⁻¹⁵"


def verify_far(cert, follow, g):
    require(
        cert["pin"] == FOCUS and follow["original"] == REPLAY and follow["trim"] == 63,
        "separate follow-up",
    )
    unit = cert["scale"]
    require(
        unit == 10**15 and [w["n"] for w in cert["rows"]] == [31, 127, 511, 4095],
        "registered distances",
    )
    require(max(h for _, h in g["rows"][8:]) * 10 <= 7 * g["unit"], "nine-walk tails")
    for w in cert["rows"]:
        hit = w["n"] == 4095
        require(
            w["short"][1] < unit
            and w["long"][1] < unit
            and 51 * (w["flip_error"][1] + 682776 * 10**9) < 50 * unit,
            "off-focus bounds",
        )
        require(w["focus"][0] > unit if hit else w["focus"][1] < unit, "focus guard")
        require(
            w["field"][0] > 0 if hit else w["field"] == w["delta"] == [0, 0],
            "clipped field",
        )
    final = cert["rows"][-1]
    rows = {w["mode"]: w for w in follow["rows"]}
    require(
        len(follow["rows"]) == 5 and set(rows) == {"full", "flip", "L", "R", "quiet"},
        "retained arms",
    )
    for mode, row in rows.items():
        expected = mode == "full"
        require(
            row["cut"] and row["n"] == 4095 and row["native"]["guard"] > 0,
            "native scope",
        )
        for replay, tick in [(row, 8191), (row["native"], 1)]:
            require(
                [(t, j) for t, j, h in replay["events"] if h > 0]
                == ([(tick, 0)] if expected else []),
                "interception",
            )
        require(
            row["native_delta"]
            == row["native"]["power"] - rows["quiet"]["native"]["power"],
            "matched quiet",
        )
        if not expected:
            require(
                row["native_delta"] == 0 and row["trigger_peak"] < 0.98,
                "silent control",
            )
    full = rows["full"]
    require(
        full["stocks"] == rows["flip"]["stocks"]
        and final["focus"][0] <= unit * full["trigger_peak"] <= final["focus"][1],
        "matched peak",
    )
    require(final["delta"] == [11707889, 11707890], "ideal contrast")
    miss = F.from_float(full["native_delta"]) - F(final["delta"][1], unit)
    require(0 < miss < F(1, 10**13), "preserve finite resolution miss")
    return dict(
        follow, ideal=final["delta"], scale=unit, excess_above_upper=float(miss)
    )


WORDS = "1feb6ea39667cbcb644a01d8ba3aef9dac0fc5fec82d652725df2d1daee35b8c"
WORDPREP = WEDGE + ", fixed ρ²≤N≤1.02ρ², all launches, 0≤resolution≤gain(r*)N−τ"
PORT = "OR over {0,+1} of h>resolution, T consecutive ticks strictly after 100, T≥2"
COUNT = "exactly 2T−1 binary words, empty, T singles, T−2 pairs at separation two"
CALM = "fixed finite alphabet constant on an equilibrium neighborhood"
BITS = "at most O(log T) bits of word diversity"
TOPOLOGY = "product topology on the full forward invariant guard"


def verify_words(doc):
    require(doc["pin"] == LAST, "late-word dependency")
    price = F(".00004") * F("1.02") ** 2
    require(
        250 * price / (F(".00001") - F(".15") * price) == F(doc["sample_price"]) < 2800,
        "A sample price",
    )
    require(F(".102") < F(".4") * F(".26"), "summable radius error")
    for t in range(2, 16):
        # Restrict possible pairs including crossings of either window boundary.
        bits = (1 << t) - 1
        masks = {0} | {1 << i for i in range(t)}
        for i in range(-2, t):
            masks.add(sum(1 << j for j in (i, i + 2) if j >= 0) & bits)
        require(len(masks) == 2 * t - 1, "boundary words")
    require(
        doc["windows"] == [[2**k, 2 ** (k + 1) - 1] for k in (10, 16, 24, 32)],
        "large word counts",
    )


def claims():
    yield "quiet_exact", WORDPREP, PORT, COUNT, LAW
    yield "quiet_rate", SMALL, CALM, BITS, LAW
    yield "quiet_topology", SMALL, TOPOLOGY, "zero topological entropy", LAW
    yield (
        "quiet_gram",
        SMALL,
        "A site power ≥.00001 at any site",
        "fewer than 2800 distinct sample ticks from tick 50",
        LAW,
    )
    yield (
        "far_prior",
        EARLIER,
        ARMS,
        "all five preparations silent at each distance",
        ALLTIME,
    )
    yield "far_hit", DISTANT, ARMS, SOLE, ALLTIME
    yield "far_bound", DISTANT, READER, BAND, ALLTIME
    yield "far_native", DISTANT, ARMS, SOLE, LOCAL
    yield (
        "far_miss",
        DISTANT,
        READER,
        "positive but above ideal upper endpoint by less than 10⁻¹³",
        LOCAL,
    )
    yield (
        "last_envelope",
        CAP,
        "supremum over allowed launches at t≥100",
        "max H(t+1)=[gain(R_t)N−τ]₊ with R from zero field and both radii .15",
        LAW,
    )
    yield "last_count", CAP, EVENTS, TWO, LAW
    yield "last_equal", CRIT, EVENTS, UNBOUNDED, LAW
    yield "last_quiet", QUIET, "all ticks", "field remains zero", LAW
    yield (
        "last_below",
        WEDGE + ", fixed cap strictly below ρ²",
        EVENTS,
        "uniform finite deadline",
        LAW,
    )
    yield (
        "last_pair",
        START,
        "unit x direction at focus",
        "positive at t+1 and t+3",
        LAW,
    )
    yield "last_single", START, "(3,−1)/√10 at focus", "isolated maximum at t+1", LAW
    yield "clear_active", SMALL, "count, no deadline", ACTIVE, LAW
    yield (
        "clear_inverse",
        COMMON,
        "orthogonal blank through tick 49 then free pullback",
        MAP,
        LAW,
    )
    for k, p in (("full", PREP), ("trim", TRIM)):
        yield "focus_" + k, p, ARMS, SOLE, LATE
    yield "focus_native", PREP, ARMS, SOLE, SAVED
    yield "focus_miss", TRIM, ARMS, MISSING, SAVED


def register(add, hashes, root, local):
    g = pinned(local / "free_gram_bounds.json", GRAM)
    c = pinned(root / "clearwave/audit.json", CLEAR)
    i = pinned(root / "waveinverse/audit.json", INVERSE)
    f = pinned(root / "focusarms/audit.json", FOCUS)
    data = verify_panel(pinned(local / "intercept.json", REPLAY))
    last = pinned(root / "lasttick/audit.json", LAST)
    verify_last(last, g)
    words = pinned(root / "quietwords/audit.json", WORDS)
    verify_words(words)
    hashes["quietwords"] = WORDS
    cert = pinned(root / "farfocus/audit.json", FAR)
    follow = verify_far(cert, pinned(local / "intercept_far.json", FOLLOW), g)
    hashes.update(farfocus=FAR, intercept_far=FOLLOW)
    hashes["lasttick"] = LAST
    verify_prices(g, c, i)
    verify_focus(g, f)
    hashes.update(
        clearwave=CLEAR,
        waveinverse=INVERSE,
        focusarms=FOCUS,
        intercept=REPLAY,
        free_gram_bounds=GRAM,
    )
    for name, p, o, key, grade in claims():
        if name.startswith("quiet_"):
            when = {"quiet_exact": "ticks >100", "quiet_gram": "ticks ≥50"}.get(
                name, "growing horizon"
            )
            src, time, receipt = "quietwords", when, words
        elif grade == ALLTIME:
            src, time, receipt = (
                "farfocus",
                "all forward ticks at stated distances",
                cert,
            )
        elif grade == LOCAL:
            src, time, receipt = (
                "intercept_far",
                "walks 0..4695, central native window only",
                follow,
            )
        elif name.startswith("last_"):
            src, time, receipt = (
                "lasttick",
                (
                    "all ticks"
                    if name == "last_quiet"
                    else "field ticks strictly after 100"
                ),
                last,
            )
        elif grade == SAVED:
            src, time, receipt = "intercept", "n=31,127,511", data
        elif grade == LATE:
            src, time, receipt = "focusarms", "unbounded odd n, no onset supplied", f
        elif name == "clear_active":
            src, time, receipt = "clearwave", "after 50 ticks", c
        else:
            src, time, receipt = "waveinverse", "scattering limit", i
        add(src, RULE, p, o, time, key, True, receipt, grade=grade, fact_id=name)


def review(check):
    out = {
        name: check(RULE, k, prep=p, obs=o, grade=g) for name, p, o, k, g in claims()
    }
    for name, p, o, k, g in [
        (
            "clear_deadline",
            SMALL,
            "count, no deadline",
            "no field after tick 14518",
            LAW,
        ),
        (
            "clear_changed",
            SMALL,
            "orthogonal blank through tick 49 then free pullback",
            MAP,
            LAW,
        ),
        ("quiet_forced", QUIET, PORT, COUNT, LAW),
        ("quiet_floor", WEDGE + ", arbitrary resolution", PORT, COUNT, LAW),
        ("quiet_analog", SMALL, "unrestricted analog history", BITS, LAW),
        ("quiet_norm", SMALL, "global norm topology", "zero topological entropy", LAW),
        ("last_large", SMALL, EVENTS, TWO, LAW),
        ("last_early", CAP, "including first 100 ticks", TWO, LAW),
        ("last_equilibrium", QUIET, EVENTS, UNBOUNDED, LAW),
        ("last_deadline", CRIT, EVENTS, "uniform finite deadline", LAW),
        ("far_precision", DISTANT, READER, BAND, LOCAL),
        ("far_every", TRIM + ", all odd n≥4095", ARMS, SOLE, ALLTIME),
        ("far_finite", EARLIER, ARMS, SOLE, ALLTIME),
        ("focus_premature", TRIM, ARMS, SOLE, SAVED),
        ("focus_never", TRIM, ARMS, MISSING, LATE),
    ]:
        out[name] = check(RULE, k, prep=p, obs=o, grade=g)
    return out
