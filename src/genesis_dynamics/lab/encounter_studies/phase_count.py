"""Spatial flash densities. Keep targeted native histories separate from torus limits."""

from fractions import Fraction
from math import comb

import numpy as np

from . import bath_census, clear_wave, count_rank, reserve_price, split_count
from .fabric_freeze import ROOT, pinned
from .stock_filter import require

PHASE = "5b43b3e7c23fdd0a56813496214b28db6f8e3d61ff6af66e086e699cb56b785a"
BATH = "178c22d68a9dbeeb146782d76a4bbffcf564cefca4831f10c77b5bb9fe9813b5"
RAW = "4caf6d2fd08d4da31bab8009fe373546f3445b8d66f313f12c6daed134e51c36"
PEAK = "490a193ff4ea9a1c911fa67c4af7d91bca5175cbb63c4ca8ecdfca87aec16416"
RULE = "negative Product23 phase train, synchronized quiet references and initially empty B"
BASE = (
    "four plane waves on infinite line with k from (3,4),(5,12),(8,15),(20,21), "
    "fixed phases, pulse ερ u repeated every 64 sites on A, support in [-1,1], norm ≤2"
)
SINGLE = (
    BASE
    + ", single facing, equal major radii ρ/4, right or J-reflected left separately"
)
MIXED = BASE + ", modes 1,2 right and 3,4 left, major radii ρ a_i from onebath"
COUNT = "spatial fraction per trial of h>0 at tick 2n+1 divided by ε², spatial limit before ε↓0"
TIME = "|j|≤16, n=0..6 per cluster through tick 13"
WEAK = "conditional deterministic spatial density"
UNIQUE = "analytic finite aperture, 0<ε≤10⁻⁵"
FINITE = "binary64 conditioned single-facing controls only"
TINY = "64 sites, seam-free |j|≤31−tick, two signed paths, alternating phase offsets ±.25√ε around 0 or π at (1,0) or (2,1), ε=.001,.0001"
READ = "target flash and B power at next right site vs disabled turn"
ISOTROPIC = "leading density is .23179193286994 times local free pulse power (rounded)"
PROJECTED = "leading density is .20953355790913 times squared projection of free pulse onto major axis (rounded)"
ONE = "at most one activation per cluster"
DARK = "zero local free pulse gives zero leading density"


def geometry(phase, bath, peaks):
    require(
        bath["pins"] == {"phasecount": PHASE} and bath["offsets"] == [32, 6],
        "phase scope",
    )
    k = np.arctan2([4, 12, 15, 21], [3, 5, 8, 20])
    omega = np.arccos(0.6 * np.cos(k))
    d = 0.8 * np.cos(k) / (np.sin(omega) + np.sin(k))
    f = np.sqrt((1 + d * d) / 2)
    a = f / (1 - d * d)
    a /= a @ f

    def near(bounds, v):
        lo, hi = np.asarray(bounds).T / 10**15
        require(
            np.all((lo - 2e-15 <= v) & (v <= hi + 2e-15)), "phase interval comparison"
        )

    require(phase["unit"] == bath["unit"] == 10**15, "phase units")
    near(phase["d"], d)
    near(bath["weights"], a)
    v = a * d / f
    q = np.diag(a * f) - np.outer(v, v)
    for h, doc, key in (
        (np.eye(4) / 4 - np.outer(d, d) / 16, phase, "projected"),
        (q, bath, "count"),
    ):
        det = np.linalg.det(h)
        require(np.linalg.eigvalsh(h).min() > 0.19, "isolated maxima")
        near(doc["det"], det)
        near(doc[key], 1 / (8 * np.pi**2 * np.sqrt(det)))
    require(np.max(abs(q - peaks["half_hessian"])) < 1e-14, "mixed curvature")
    # Recheck all offsets, including the portion omitted by the initial ±20 scout.
    ph = np.array([p["phi"] for p in peaks["peaks"]])
    require(
        ph.shape == (4, 4) and max(p["error"] for p in peaks["peaks"]) < 3e-8,
        "four phase controls",
    )
    axis = np.array([[2, 1], [2, 1], [-1, 2], [-1, 2]]) / np.sqrt(5)
    minor = axis[:, ::-1] * [1, -1] * d[:, None]
    post = (np.cos(ph - omega) * a) @ axis + (np.sin(ph - omega) * a) @ minor
    for pair, boxes in zip(post[::-1], bath["post"], strict=True):
        near(boxes, pair)
    require(
        min(abs(post[:, 0] * post[:, 1])) > 0.12
        and set(np.sign(post.prod(axis=1))) == {-1, 1},
        "opposite read signs",
    )
    j, n = np.mgrid[-32:33, 0:7].reshape(2, -1)
    shift = j[:, None] * k * [1, 1, -1, -1] - n[:, None] * omega
    rays = np.exp(1j * ph)
    dist = np.sum(
        abs(
            rays[None, :, None, :] * np.exp(1j * shift[:, None, None, :])
            - rays[None, None, :, :]
        )
        ** 2,
        axis=-1,
    )
    dist[((j == 0) & (n == 0))[:, None, None] & np.eye(4, dtype=bool)] = np.inf
    i, l, r = np.unravel_index(dist.argmin(), dist.shape)
    floor = bath["chord2_floor"] / bath["unit"]
    require(
        abs(floor - dist.min()) < 2e-14
        and floor > 0.12
        and 16 * (0.04 + 1.2 * 0.03) ** 2 < 0.12,
        "phase separation",
    )
    return {
        "chord2": float(dist.min()),
        "offset": [int(j[i]), int(n[i])],
        "peak_indices": [int(l), int(r)],
    }


def controls(raw, phase):
    rows = raw["rows"]
    weak = [r for r in rows if r["eps"] in (0.001, 0.0001) and r["delta"] == 0.25]
    active = [r for r in weak if r["H"] > 0]
    require(
        len(weak) == 32
        and len(active) == 16
        and all(
            not r["blank"]
            and r["guard"] > 0
            and [(x[0], x[1]) for x in r["events"]]
            == ([(2 * r["aim"][0] + 1, r["aim"][1])] if r["H"] else [])
            for r in weak
        ),
        "isolated or dark",
    )
    predictions = {
        (sign, n): [Fraction(x), Fraction(y), Fraction(total)]
        for sign, n, x, y, total in phase["paths"]
    }
    for r in weak:
        x, y, total = predictions[r["sign"], r["aim"][0]]
        require(
            x + y == total
            and abs(r["projection"] ** 2 - float(x if r["side"] == 1 else y)) < 1e-8,
            "free projection",
        )
    err = max(abs(r["B_right"] - r["B_prediction"]) for r in weak)
    require(
        err < 2e-13 and min(abs(r["B_right"]) for r in active) > err,
        "reader resolution",
    )
    leaks = sum(bool(r["blank"]) for r in rows if r["delta"] == 0)
    multi = sum(len(r["events"]) > 1 for r in rows if r["eps"] == 0.12)
    nulls = sum(not r["events"] for r in rows if r["delta"] == 2)
    require(
        leaks > 0 and multi > 0 and nulls == 16, "retain precision misses and stress"
    )
    return {
        "weak": len(weak),
        "hits": len(active),
        "nulls": nulls,
        "aligned_blank_leaks": leaks,
        "stress_multiple": multi,
        "max_error": err,
    }


FIX = "8f8b756afccd65315e67086ce398fa63207bfa0f6be9ccc47755b451a16b9b09"
FILTER = (
    "onebath, fixed q[0..32] on x(−1−4j), ±y(1+4j), isolated copies with spacing ≥512"
)
STOCK = "equal incremental normalized power 2E ε²ρ² for both signs at every phase"
PATHS = (
    "left, right, plus, minus leading counts in units of C ε² are 9/25,16/25,1/25,49/25"
)
SUM = "summed leading counts in units of C ε² equal 2E for either sign"
FIXED = "conditional fixed-filter density with exact launch budget"


def fixed_check(doc):
    require(doc["pins"] == {"onebath": BATH}, "fixed filter dependency")
    q = list(map(Fraction, doc["q"]))
    E = Fraction(doc["one_arm"])
    require(
        len(q) == 33 and q[0] == 1 and sum(x * x for x in q) == E and 1 < E < 2,
        "filter stock",
    )
    # Chebyshev T4(cos k) gives the rational coefficient of each root pair.
    roots = [
        8 * x**4 - 8 * x * x + 1
        for x in map(Fraction, ("3/5", "5/13", "8/17", "20/29"))
    ]
    require(
        len(set(roots)) == 4 and max(map(abs, roots)) < 1, "distinct conjugate pairs"
    )
    poly = [Fraction(1)]
    for x in roots:
        poly = np.convolve(poly, [Fraction(1), -2 * x, Fraction(1)]).tolist()
    rem = q.copy()
    for i in range(24, -1, -1):
        lead = rem[i + 8]
        for j, v in enumerate(poly):
            rem[i + j] -= lead * v
    require(not any(rem), "exact zero overlap with bath")
    require(
        all(sum(q[i + j] * v for j, v in enumerate(poly)) == 0 for i in range(1, 25)),
        "minimum norm on constraint space",
    )
    for row, (x, y) in zip(
        doc["rows"], ((0, 0), (1, 0), (0, 1), (1, 1), (1, -1)), strict=True
    ):
        require(
            list(map(Fraction, row))
            == [
                x,
                y,
                E * (x * x + y * y),
                x * x + y * y,
                Fraction((3 * x - 4 * y) ** 2, 25),
            ],
            "path accounting",
        )
    return {"one_arm": float(E), "paths": [r[-1] for r in doc["rows"]]}


WORDS = "e5137cb3b2020b3cc58f056969870a2458a2b1b3d5f53148bc4d1390819bf90f"
TRAIN = (
    MIXED
    + ", one shared four-phase vector translated globally, fixed weak pulse 0<ε≤10⁻⁵"
)
BITS = "all 231 strict h>0 bits per trial, |j|≤16, ticks 1,3,…,13"
LIMIT = "at most 555 bits of history entropy across 1024 trials"
BOUND = "analytic support bound over all initial phases, any prior"
GENERAL = "one shared four-phase vector, translates of a fixed finite semialgebraic per-trial protocol with finite output alphabet and no other inputs"
LEDGER = TRAIN + (
    ", fixed designated edge schedule, all prior A outcomes in conditioning history, "
    "common conditional population and detection policy across all 64 frustrated-cycle comparisons, "
    "exact conditional no-signalling, mean oriented correlation ≥cos(π/64), A transcript determined by these bits"
)
IMPOSSIBLE = "the 64-edge conditional benchmark can be sustained for 1024 trials from this transcript alone"


def word_cap(trials, tests):
    """Distinct strict binary vectors. A small common downward shift keeps zeros off."""
    if trials < 1 or tests < 1:
        raise ValueError("positive count required")
    # Four fundamental and four doubled frequencies, plus sum and
    # difference for each unordered pair. Two real coordinates per pair ±k.
    dimension = 2 * (4 + 4 + 2 * comb(4, 2))
    return sum(
        comb(trials * tests, i) for i in range(min(dimension, trials * tests) + 1)
    )


def word_check(doc):
    require(
        doc["pins"] == {"onebath": BATH} and doc["dimension"] == 40,
        "shared phase dimension",
    )
    for row in doc["table"]:
        n, m = row["trials"], row["tests_per_trial"]
        bits = (word_cap(n, m) - 1).bit_length()
        require(row["bits"] == bits and 25 * bits < 24 * n, "record capacity")
    require(
        any(
            (x["trials"], x["tests_per_trial"], x["bits"]) == (1024, 231, 555)
            for x in doc["table"]
        ),
        "full aperture",
    )
    require(
        16 * (Fraction(22, 7) / 64) ** 2 < Fraction(1, 25), "conditional entropy floor"
    )
    return {
        "characters": 40,
        "tests": 33 * 7,
        "trials": 1024,
        "cap": word_cap(1024, 231),
        "bits": 555,
    }


FIRST_PIN = "b5079dd9a9849404589425a4ec8d58f1b961f6555726d114d441bf0daa8a0127"
FIRST = (
    "onebath shared translated phases, fixed schedules, disjoint trial cones, fixed compact ερ u, "
    "uniform positive rails to first hit, A walks 0..N"
)
FIRST_BITS = "earliest strict h>0 time and all tied sites, or empty, no amplitudes"
FIRST_LEDGER = FIRST + ", launch radius 1" + LEDGER.removeprefix(TRAIN)
FLOORS = {1024: 619, 4096: 38809847502142}
DETECTION = FIRST + ", spatial density first, ε‖u‖→0, liminf hit fraction ≥1/2"
HALF = "liminf (N+1) ε² ‖u‖² ≥1/(2C)>2.157"
NECESSARY = "necessary only for conditional entropy >.96T from earliest records alone"


def first_cap(trials, radius, walks):
    if radius < 0 or walks < 0:
        raise ValueError("nonnegative aperture and horizon required")
    return word_cap(trials, (walks + 1) * (walks + 2 * radius + 1))


def first_check(doc, bath):
    require(
        doc["pins"] == {"onebath": BATH, "countwords": WORDS},
        "first record dependencies",
    )
    floor = Fraction(bath["unit"], 2 * bath["count"][1])
    require(
        floor == Fraction(doc["half_floor"]) and floor > Fraction(2157, 1000),
        "weak detection price",
    )
    bounds = {}
    for row in doc["records"]:
        t, radius, n = row["trials"], row["radius"], row["necessary_walks"]
        threshold = 1 << (24 * t)
        require(
            first_cap(t, radius, n - 1) ** 25
            <= threshold
            < first_cap(t, radius, n) ** 25,
            "adjacent integer horizon bounds",
        )
        if radius == 1:
            bounds[t] = n
    require(all(bounds.get(t) == n for t, n in FLOORS.items()), "radius one cutoffs")


def cases():
    yield from bath_census.cases()
    yield from split_count.cases()
    yield from count_rank.cases()
    for t, n in FLOORS.items():
        yield (
            f"first_{t}",
            f"N≥{n} necessary at T={t}",
            FIRST_LEDGER,
            FIRST_BITS,
            NECESSARY,
            True,
        )
    yield (
        "first_half",
        HALF,
        DETECTION,
        "spatial density of any first hit",
        "conditional asymptotic union bound",
        True,
    )
    yield (
        "first_cap",
        "word count ≤Σ_{i=0}^40 binom(T(N+1)(N+2R+1),i)",
        FIRST,
        FIRST_BITS,
        BOUND,
        True,
    )
    yield "words_bound", LIMIT, TRAIN, BITS, BOUND, True
    yield (
        "words_general",
        "logarithmic upper bound on history bits as trial count grows",
        GENERAL,
        "fixed finite output per trial",
        BOUND,
        True,
    )
    yield (
        "words_conditional",
        IMPOSSIBLE,
        LEDGER,
        BITS,
        "conditional entropy comparison",
        False,
    )
    yield "phase_budget", STOCK, FILTER, "initial stock above bath", FIXED, True
    yield "phase_paths", PATHS, FILTER, COUNT + ", j=1", FIXED, True
    yield "phase_sum", SUM, FILTER, COUNT + ", all affected sites", FIXED, True
    yield "phase_right", PROJECTED, SINGLE, COUNT, WEAK, True
    yield "phase_iso", ISOTROPIC, MIXED, COUNT, WEAK, True
    yield "phase_dark", DARK, MIXED, COUNT, WEAK, True
    yield (
        "phase_response",
        "right B power changes with sign of unturned xy at a hit, opposite change on left",
        MIXED,
        "turn-disabled comparison at 2n+3",
        "sufficiently small ε, conditional hit",
        True,
    )
    yield "phase_once", ONE, MIXED, "strict positive h", UNIQUE, True
    yield (
        "phase_native",
        "16 target-only and 16 dark, B errors below 2e−13 in ρ² units",
        TINY,
        READ,
        FINITE,
        True,
    )
    yield (
        "phase_stress",
        ONE,
        TINY.replace(".001,.0001", ".12"),
        "strict positive h",
        FINITE,
        False,
    )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    local = ROOT / "work/geodesic_lab/natural"
    clear_wave.register(add, hashes, root, local)
    reserve_price.register(add, hashes, root, local, BATH, RULE)
    panel = bath_census.load(root, local, hashes)
    words = word_check(pinned(root / "countwords/audit.json", WORDS))
    hashes["countwords"] = WORDS
    phase = pinned(root / "phasecount/audit.json", PHASE)
    bath = pinned(root / "onebath/audit.json", BATH)
    fixed = fixed_check(pinned(root / "fixedcount/audit.json", FIX))
    hashes["fixedcount"] = FIX
    first = pinned(root / "firstwindow/audit.json", FIRST_PIN)
    first_check(first, bath)
    hashes["firstwindow"] = FIRST_PIN
    rank = count_rank.load(root, hashes)
    split, readback = split_count.load(root, local, hashes, bath, BATH, FIX)
    geom = geometry(phase, bath, pinned(local / "phase_mixed.json", PEAK))
    stats = controls(pinned(local / "phase_count.json", RAW), phase)
    hashes.update(
        phasecount=PHASE, onebath=BATH, phase_count_native=RAW, phase_geometry=PEAK
    )
    for name, key, prep, obs, grade, value in cases():
        if grade == count_rank.GRADE:
            source, time, data = (
                "countrank",
                ("0..2R+1" if obs == count_rank.BINS else "0..2R+3"),
                rank,
            )
        elif grade == split_count.GRADE:
            source, time, data = "splitcount", "h3 and B3 then B5", split
        elif grade == split_count.FINITE:
            source, time, data = (
                "bath_read",
                "retained h3 centers through tick 5",
                readback,
            )
        elif grade == bath_census.GRADE:
            source, time, data = "phasepanel", "native ticks 1..5", panel
        elif name.startswith("first_"):
            source, time, data = (
                "firstwindow",
                "through tick 2N+1, earliest only",
                dict(
                    first,
                    limit="No sufficiency at cutoff. Half-detection bound uses spatial limits, not arbitrary phase priors.",
                ),
            )
        elif name.startswith("words_"):
            source = "countwords"
            time = (
                "fixed finite protocol as trials grow"
                if prep == GENERAL
                else "1024 trials through tick 13"
            )
            data = (
                {"scope_note": "protocol-dependent constants, no 555-bit bound here"}
                if prep == GENERAL
                else words
            )
        elif grade == FINITE:
            source, time, data = "phase_count_native", "native ticks 0..12", stats
        elif prep == FILTER:
            source, time, data = (
                "fixedcount",
                "launch and tick 5, spatial limit before ε↓0",
                fixed,
            )
        elif prep == SINGLE:
            source, time, data = "phasecount", TIME, phase
        else:
            source, time, data = (
                "onebath",
                (
                    "hits through 13, read two ticks later"
                    if name == "phase_response"
                    else TIME
                ),
                dict(bath, independent=geom),
            )
        add(
            source,
            RULE,
            prep,
            obs,
            time,
            key,
            value,
            dict(
                data,
                scope="Prepared phase backgrounds only. Targeted cases do not estimate density. No independent sampling, persistent record or larger aperture inferred.",
            ),
            grade=grade,
            fact_id=name,
        )


def review(check):
    rows = {
        name: check(RULE, key, prep=prep, obs=obs, grade=grade)
        for name, key, prep, obs, grade, _ in cases()
    }
    rows.update(clear_wave.review(check))
    rows.update(reserve_price.review(check, RULE))
    for name, key, prep, obs, grade in (
        (
            "all_events",
            "N≥619 necessary at T=1024",
            FIRST_LEDGER,
            "all later nonlinear records",
            NECESSARY,
        ),
        ("no_history", "N≥619 necessary at T=1024", FIRST, FIRST_BITS, NECESSARY),
        ("sufficient", "619 walks suffice", FIRST_LEDGER, FIRST_BITS, NECESSARY),
        (
            "biased",
            HALF,
            "arbitrarily biased phases",
            "spatial density of any first hit",
            "conditional asymptotic union bound",
        ),
        *bath_census.controls(),
        *split_count.controls(),
        *count_rank.controls(),
        ("short_filter", STOCK, MIXED, "initial stock above bath", FIXED),
        ("filter_once", ONE, FILTER, "strict positive h", UNIQUE),
        ("fresh", LIMIT, "independent phase inputs per trial", BITS, BOUND),
        ("adaptive", LIMIT, "growing trial horizon", BITS, BOUND),
        ("general_cap", LIMIT, GENERAL, BITS, BOUND),
        ("marginal", IMPOSSIBLE, TRAIN, BITS, "unconditional marginals only"),
        (
            "extra",
            IMPOSSIBLE,
            LEDGER + ", extra uncounted entropy",
            BITS,
            "conditional entropy comparison",
        ),
        ("swap", ISOTROPIC, SINGLE, COUNT, WEAK),
        ("iid", "independent event draws", MIXED, COUNT, WEAK),
        ("wide", ONE, MIXED, "unbounded horizon", UNIQUE),
        ("finite", ISOTROPIC, MIXED, COUNT, FINITE),
        ("memory", "permanent read", TINY, READ, FINITE),
        ("fixed", ISOTROPIC, MIXED, "finite ε exact rate", WEAK),
    ):
        rows["phase_" + name] = check(RULE, key, prep=prep, obs=obs, grade=grade)
    return rows
