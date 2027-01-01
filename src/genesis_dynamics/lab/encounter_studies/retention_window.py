"""Conditional long-window exclusions. No finite lifetime or radiation classifier."""

from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .mode_chart import PLANES
from .stock_filter import require

PINS = {
    "unitcover": "2a4f6a6f07b9ac798baf016e9f8d583c5b2fc74e424e277df4536ff94b4e0a3a",
    "fieldread": "6940ecf4c0f64d9b5b7afbb9f2d690c1e796d33fe21fdccd5b5b18a9492836b5",
    "fastwindow": "346a094064f7425feee555c783c85514f7980df89313b4247dd973f2a69b16a8",
    "selectionwindow": "3e38c9e682c509b2bb8e22e75bc116daa340321f7550345e15a10a1be96250d7",
}
RULE = "nominal synchronized negative23 line"
NEAR = "nearby synchronized negative23 line"
GUARDS = "fixed position and phase, infinite line, active guards, bounded stocks, r in [.1,.15], h clipped beyond 24"
FULL = "occupied even A and all r,h within fixed C epsilon^2 through radius 25"
FIELD = "all ticks h within fixed C epsilon^2 through radius 24"
TIME = "odd A norm epsilon tends to zero, M eight-tick blocks, M epsilon^8 tends to infinity"
CLAIM = "positive limiting mean odd A stock fraction in fixed finite aperture"
GRADE = "conditional nominal asymptotic exclusion"
EXT = "qualitative continuity extension"
FAMILY = (
    "one sufficiently close two-power family member per movie, full continuity hypotheses, "
    + GUARDS
)


BAND = "nominal occupied and scalar matched system with outgoing graph, both infinite tails"
UNIT = "unit circle, eight-tick sign-restored blocks"
KERNEL = "conditional matched kernel"
BAND_PINS = {
    "neutralband": "8d044c7e0fc75cae7191b33e6477729710ce0e43546cd1229e9028a166c9d2dc",
    "powerchart": "99b93f28f3db23507160747e62cb8eabe18d6fabc2a2e0e02cb5a92adcdfc8a9",
}
AT = "kernel at one equals span of two power-chart derivatives"
OFF = "nonzero matched kernel away from one"
EXTRA = "nonzero parity-neutral matched kernel at one"


def cover(d, counts=(626, 245), bits=46):
    require(d["n"] == 263 and d["scale"] == 2**bits, "Schur scales")
    maxima = []
    for cells, count in zip(d["cells"], counts, strict=True):
        require(len(cells) == count, "corrected cover only")
        end = F(0)
        for i, j, v in cells:
            require(
                0 <= j < 30 and F(i, 2**j) == end and 0 <= v < d["scale"],
                "coverage or inverse margin",
            )
            end += F(1, 2**j)
        require(end == 1, "full normalized arc")
        maxima.append(max(row[2] for row in cells))
    return maxima


MOD_PIN = "17776261fbf505619d7466b46972cd487683367dc174f411cf9dc2ee377ab806"
TUBE = (
    "fixed sufficiently small tolerance, sufficiently small global odd norm, " + GUARDS
)
LOCAL = "conditional fixed-tube exposure"
HALF = "half-infinite guarded history, fixed finite aperture"
STAYS = "odd A local amplitude has positive limsup"
COST = "unbounded cumulative eighth power of odd core norm over guarded windows"
TRACE = "all ticks h through radius 24"
STATE = "occupied even A and r,h including one-site halo"


def exposure(root, add, hashes):
    hashes["modulationlimit"] = MOD_PIN
    rows = pinned(root / "modulationlimit/audit.json", MOD_PIN)
    probes = pinned(root / "boundport/audit.json", PLANES)["trials"]
    gaps = []
    for i, (trial, row) in enumerate(zip(probes, rows, strict=True)):
        degree = 2 if i % 2 else 4
        require(
            row["plane"] == i + 1
            and row["power"] == degree
            and F(row["margin"]) > F(1, 10**7),
            "isolated harmonic",
        )
        # Independent occupied-edge sign check. On these negative cosine
        # intervals T2 is positive, so T4 is largest at the left endpoint.
        lo, hi = [F(trial["cosine_e9"] + s, 10**9) for s in (-100, 100)]
        require(-1 < lo < hi < -F(527, 625), "odd gap")
        y = 2 * lo**2 - 1
        gaps.append(F(527, 625) - (y if degree == 2 else 2 * y * y - 1))
    require(len(gaps) == 4 and min(gaps) > 0, "occupied harmonic must be open")
    detail = {
        "pins": {**PINS, **BAND_PINS, "planes": PLANES, "separation": MOD_PIN},
        "minimum_open_margin": str(min(gaps)),
        "correction": "Initial audit checked opposite edge. Require Re(mu) < 527/625.",
        "bounds": "Uniform l8 odd exposure and l4 occupied fit residual and increments. Field comparison trims fixed margins.",
        "scope": "Existential tolerances only. No entry, fixed lifetime, global scattering or chart settlement conclusion.",
    }
    for obs in (TRACE, STATE):
        for time, key in ((HALF, STAYS), ("all lengths of eight-tick blocks", COST)):
            add(
                "modulationlimit",
                RULE,
                TUBE,
                obs,
                time,
                key,
                False,
                detail,
                grade=LOCAL,
                fact_id="modulationlimit/" + ("field" if obs == TRACE else "state"),
            )


SCATTER_PIN = "09b022bfca63f0f4da5aa4e59a7e78d779a397a7112ff30920360d926f91fe7d"
LATE = "all sufficiently late ticks on half-infinite history"
SETTLE = "conditional strong scattering"
CLIPPED = GUARDS + ", sufficiently small fixed field tolerance"
CAPPED = "fixed registration, infinite active line, r in [.1,.15], h in [0,1], occupied total <= nominal + 1e-7, odd total <= 1e-6"
APERTURE = "sufficiently small all-tick field error on sufficiently large fixed finite aperture"
REMAINDER = (
    "positive residual l2 wave stock after settled chart and two free asymptotes"
)
PINS_SETTLE = "pins converge"


def scattering(root, add, hashes):
    hashes["modscatter"] = SCATTER_PIN
    doc = pinned(root / "modscatter/audit.json", SCATTER_PIN)
    for degree, line in zip((1, 2, 3), doc["lines"], strict=True):
        require(
            line["degree"] == degree
            and line["count"] == 8**degree
            and F(line["edge"]) == F((-1) ** degree * 527, 625)
            and F(line["margin"]) > F(1, 100000),
            "edge separation",
        )
    require(F(doc["live"]) > F(18, 1000), "odd live inverse")
    # Separate timing caps. k in the field numerator is raw contrast power.
    tiny = F(1, 10**6)
    outside = 2 * (1 + F(25, 16)) * F(1, 10**10) / (1 - F(64, 100)) + F(388, 10**9)
    require(
        outside == F(doc["outside"]) < tiny
        and 16 * F(15, 100) ** 2 * tiny <= F(1, 2**21),
        "wing source",
    )
    boundary = F(doc["boundary"])
    require(boundary == F(1, 10**8), "field boundary")
    # GeodesicBathLaws warm, recover and cool. After recovery r >= 1/8.
    h = F(1)
    for _ in range(180):
        h = max(F(1, 10), h - F(1, 200))
    require(h == F(1, 10), "warm")
    for _ in range(160):
        h = max(boundary, F(12, 13) * h - F(1, 2**21))
    require(h == boundary and F(12, 13) * h < F(1, 2**21), "final clip")
    for label, prep, obs in (("clipped", CLIPPED, TRACE), ("capped", CAPPED, APERTURE)):
        detail = {
            "edge": doc["lines"],
            "exposure": MOD_PIN,
            "closure": label,
            "outcome": "One nearby clock plus two free waves in spatial l2. Four class powers balance separately.",
            "limit": "No proof of entry, stability, return to original pins, nonzero export or mechanical recoil.",
        }
        if label == "capped":
            detail.update(warm=180, recover=1, cool=160, clip=1, outside=str(outside))
        for key, value in ((PINS_SETTLE, True), (REMAINDER, False)):
            add(
                "modscatter",
                RULE,
                prep,
                obs,
                LATE,
                key,
                value,
                detail,
                grade=SETTLE,
                fact_id="modscatter/" + label,
            )


ENTRY_PIN = "cfb75d8282f4c9e8c3ff06d39816d37041fb69ce1efbaa34e75d383dae9edb02"
PORT_PIN = "73789d96bfef5ea7f2c50fa43ed3ae28edb8da960c3fba3fe2af5b3d8a40023f"
ACCESS = "infinite synchronized active line, fixed powers <=1.1 per class, fixed B and references, radii [.1,.15], fixed h in [0,1] tending to zero, norm sphere with arbitrary finite remote redistribution in a nonzero occupied A class"
ENTRY = "conditional Baire category"
BASIN = "eventual residence in sufficiently small registered closed tube"
MEAGER = "meager basin"
OPEN = "open patch of survivors"


def late_entry(root, add, hashes):
    """Rank after rebasing just before the first pulse, irrespective of delay."""
    hashes["lateentry"] = ENTRY_PIN
    cert = pinned(root / "lateentry/audit.json", ENTRY_PIN)
    ports = pinned(root / "remotecone/audit.json", PORT_PIN)["ports"]
    require([row["j"] for row in cert] == [22, 23, -22, -23], "both arms and parities")
    for row in cert:
        j = row["j"]
        bounds = []
        for fast in (True, False):
            cells = [
                v
                for v in ports
                if v["fast"] == fast and v["port"] == [0, j, 3 if j > 0 else 2]
            ]
            require(bool(cells), "inward column")
            left = end = F(cells[0]["low"])
            for v in cells:
                proof = v["proof"]
                require(
                    end == F(v["low"]) == F(proof["beta"]) and end < F(v["high"]),
                    "port interval",
                )
                require(
                    F(proof["dyadic"])
                    + max(F(proof["interval"]) + F(proof["outer"]) / 10, F(proof["lu"]))
                    < 1,
                    "port inverse",
                )
                end = F(v["high"])
            bounds.append((left, end))
        (fast_lo, _), (slow_lo, slow_hi) = bounds
        require(fast_lo > slow_hi > slow_lo > 1, "distinct growing roots")
        det = 1 / slow_hi - 1 / fast_lo
        require(
            det == F(row["det_floor"]) > F(6, 1000)
            and 2 / det == F(row["cost_ceiling"]) < 330,
            "rebased rank",
        )
    detail = {
        "ports": PORT_PIN,
        "rank": cert,
        "access": "Rotate a nonzero projection on a two-dimensional remote launch span within one power sphere.",
        "delay": "Fix clearance and k before prefix accuracy. Rebase at restored block k for pulses at walks 4k and 4k+4.",
        "limit": "Countable registrations retaining occupied access only. No probability, launch fate or uniform input sensitivity.",
    }
    for time, key, value in (
        ("fixed phase-zero entry then forever", OPEN, False),
        ("arbitrary finite entry then forever", MEAGER, True),
        ("arbitrary finite entry then forever", OPEN, False),
    ):
        add(
            "lateentry",
            RULE,
            ACCESS,
            BASIN,
            time,
            key,
            value,
            detail,
            grade=ENTRY,
            fact_id="lateentry/" + time,
        )


PROBE_PIN = "86313e187cec93498ddcf366c9da094bf63c4ac3992c7fa7c4e67ccafbed8c4f"
PROBE_ACCESS = "infinite synchronized active line, fixed A and opposite B class, fixed references and c0 field in [0,1], radii [.1,.15], powers <=1.1 per class, full nonzero B power sphere on registered +/-22 parity with arbitrary remote redistribution"


def probe_entry(root, add, hashes):
    from .dark_escape import PIN

    require(hashes["darkescape"] == PIN, "completed quadratic drive required")
    doc = pinned(root / "probeentry/audit.json", PROBE_PIN)
    hashes["probeentry"] = PROBE_PIN
    rows = pinned(root / "darkescape/audit.json", PIN)["rows"]
    prices = []
    for row in rows:
        z = row["proof"]
        prices.append(
            F(z["dyadic"]) + max(F(z["interval"]) + F(z["outer"]) / 10, F(z["lu"]))
        )
    require(
        [r["proof"]["orientation"] for r in rows] == doc["signs"] == [-1] * 4
        and max(prices) == F(doc["max_price"]) < F(425, 100000),
        "nonzero complete response",
    )
    require(
        F(doc["ratio_bound"]) == F(1002, 1000) ** 2 / F(100646381, 10**8) < 1,
        "summable after rebasing",
    )
    # The four equal-stock preparations have common baseline scaling.
    # Their first variations cancel and only the first pair arrives at fixed j.
    signs = (1, 1, -1, -1)
    require(sum(signs) == 0 and doc["corners"] == 3969, "balanced comparison")
    for line in ((1, -1, 0, 0), (0, 0, 1, -1)):
        require(sum(s * x for s, x in zip(signs, line)) == 0, "first variation")
    detail = {
        "source": PIN,
        "receipt": doc,
        "comparison": "Equal-norm remote v and w with common rescaling. Signed second difference tends to twice Q after discount.",
        "limit": "Full power sphere only. No probability, fixed beam, prescribed incoming source or individual fate.",
    }
    for time, key, value in (
        ("fixed phase-zero entry then forever", OPEN, False),
        ("arbitrary finite entry then forever", MEAGER, True),
        ("arbitrary finite entry then forever", OPEN, False),
    ):
        add(
            "probeentry",
            RULE,
            PROBE_ACCESS,
            BASIN,
            time,
            key,
            value,
            detail,
            grade=ENTRY,
            fact_id="probeentry/" + time,
        )


ECHO_PIN = "8f179d5209c22af7b61f52189be75d3714797aa332d62564e1bde57d5dfbe3dd"
ECHO_NATIVE = "38d7b4603bc768b8a4b3f056c52e8865b1f5ff33f9a68c928f272a24aa8c1cd3"
PATCH = "exact static two-pin chart with pin sup <= 1.5e-15, B6 x(-20) and y(20) each 1/2000, otherwise dark"
ECHO = "two normalized B10 outer powers at +/-20 divided by probe square"
READ = "equal echo pair possible at distinct pins"
EXACT_READ = "conditional real two-port read"


def echo(root, add, hashes):
    hashes["echoread"] = ECHO_PIN
    doc = pinned(root / "echoread/audit.json", ECHO_PIN)
    data = pinned(ROOT / "work/geodesic_lab/natural/echo_native.json", ECHO_NATIVE)
    scale = doc["scale"]
    require(
        F(doc["pin"]) == F(15, 10**16) and data["residual"] < 1e-13,
        "nominal matched solve",
    )
    for row, actual in zip(doc["rows"], data["jacobian"], strict=True):
        for (lo, hi), x in zip(row, actual, strict=True):
            require(lo <= x * scale <= hi, "independent pin response")
    # Integrate each Jacobian entry over the segment between two pins.
    # The averaged matrix remains in the interval box and is nonsingular.
    (a, b), (c, d) = doc["rows"]
    floor = min(x * y for x in a for y in d) - max(x * y for x in b for y in c)
    require(
        floor > 0 and 0 < doc["det"][0] <= data["det"] * scale <= doc["det"][1],
        "uniform field rank",
    )
    require(
        0 < doc["slope"][0] <= doc["slope"][1] < 2 * scale,
        "strict echo slope magnitude",
    )
    upper = max(sum(max(map(abs, v)) for v in row) for row in doc["rows"])
    require(4 * F(doc["pin"]) * upper / scale < F(12, 10**23), "patch signal ceiling")
    misses = 0
    for row, arms in zip(
        data["rows"], [(0, 0), (1, 0), (0, 1), (1, 1), (1, -1)], strict=True
    ):
        require(
            (row["left"], row["right"]) == arms
            and row["guard"] > 0
            and row["error"] < 1e-11,
            "seeded replay",
        )
        for i, on in enumerate(arms):
            lo, hi = doc["predicted"][i]
            y = F(row["decimal"][i])
            if on:
                require(lo <= y * scale <= hi, "decimal seeded echo")
                misses += int(not lo <= row["read"][i] * scale <= hi)
            else:
                require(0 <= y < F(1, 10**90), "blank")
    add(
        "echoread",
        RULE,
        PATCH,
        ECHO,
        "phase 6 to 10",
        READ,
        False,
        {
            "seed": ECHO_NATIVE,
            "det": data["det"],
            "binary64_interval_misses": misses,
            "limit": "Rank is analytical. Decimal replay tests the seed alone. No usable resolution, prior write, or nondestructive read established.",
        },
        grade=EXACT_READ,
    )


EARLY = "c6d76f434ecc39209e4db2fae74e23a022ec478f4b2ad6262de17d8077cd81b9"
EARLY_RUN = "c204bd5cef9ff2ca142ed5b9521d2aa025044b7812435ecfc9746da14a43e334"
EARLY_PREP = "exact registered phase-six clocks on closed pin square +/-1e-11, B6 normalized (1/8,1/8) at -2,+3 only"
EARLY_OBS = "normalized B8 powers at -1,+4 each divided by 1/32"
SLOPE = (
    "two-port ratio gap / distinct pin gap strictly between .010 and .037 in sup norm"
)
PANEL = "four frozen earlyphase preparations"
TINY = "four old tiny-pin preparations at new ports"
ORDERS = "all eight ratios within tolerance and all twelve pair orders correct"
DISTINCT = "at least one distinct binary64 pair"


def early_bounds(doc):
    s = doc["scale"]
    require(
        F(doc["pin"]) == F(1, 10**11)
        and doc["launch"] == [-2, 3]
        and doc["read"] == [-1, 4]
        and F(doc["pulse"]) == F(1, 8),
        "two-tick protocol",
    )
    # Average the field Jacobian along the pin segment, then use the
    # componentwise mean value theorem for the scalar probe response.
    (a, b), (c, d) = doc["rows"]
    det = min(x * y for x in a for y in d) - max(x * y for x in b for y in c)
    A, B, C, D = [max(map(abs, v)) for v in (a, b, c, d)]
    slopes = [p[1] for p in doc["predicted"]]
    require(
        len(slopes) == 2 and all(0 < l <= h for l, h in slopes) and det > 0,
        "positive read slope and field rank",
    )
    low = F(min(l for l, h in slopes) * det, s * s * max(A + C, B + D))
    high = F(max(h for l, h in slopes) * max(A + B, C + D), s * s)
    require(
        F(doc["lower"]) == F(1, 100) < low <= high < F(37, 1000) == F(doc["upper"]),
        "strict read aperture",
    )
    return [str(low), str(high)]


def early_read(root, add, hashes):
    from itertools import combinations

    doc = pinned(root / "earlyphase/audit.json", EARLY)
    run = pinned(ROOT / "work/geodesic_lab/natural/short_score.json", EARLY_RUN)
    forecast, launch = run["pins"]
    prep = pinned(root / "earlyphase/prepare.json", forecast)
    require(
        launch == prep["launch"] == run["new"]["pin"]
        and run["old"]["pin"]
        == "fab66cc2742a09268eddbac13f8c0427f35fe10c17505c538e564134569f96b1",
        "paired launches",
    )
    truth = {r["id"]: [F(x, prep["scale"]) for x in r["ratio"]] for r in prep["pred"]}
    require(len(truth) == 4, "four frozen inputs")
    hashes["earlyphase"] = EARLY

    def record(name, setup, key, value, grade, detail):
        add(
            "earlyphase",
            RULE,
            setup,
            EARLY_OBS,
            "phase 6 to 8",
            key,
            value,
            detail,
            grade=grade,
            fact_id=name,
        )

    record(
        "early_bound",
        EARLY_PREP,
        SLOPE,
        True,
        EXACT_READ,
        {
            "bounds": early_bounds(doc),
            "norm": "sup",
            "scope": "Separate prepared copies. No universal numerical resolution.",
        },
    )
    for key, tol, grade in (
        ("binary64", F(1, 10**14), "binary64"),
        ("ratios", F(1, 10**27), "Decimal55"),
    ):
        values = {r["id"]: list(map(F, r[key])) for r in run["new"]["records"]}
        require(values.keys() == truth.keys(), "matched panel")
        errors = [abs(values[i][j] - truth[i][j]) for i in truth for j in range(2)]
        orders = [
            (values[i][j] - values[k][j]) * (truth[i][j] - truth[k][j]) > 0
            for i, k in combinations(truth, 2)
            for j in range(2)
        ]
        require(max(errors) <= tol and all(orders), "frozen ratios and strict signs")
        record(
            "early_" + key,
            PANEL,
            ORDERS,
            True,
            grade,
            {
                "run": EARLY_RUN,
                "forecast": forecast,
                "max_error": str(max(errors)),
                "tolerance": str(tol),
                "orders": sum(orders),
            },
        )
    old = run["old"]["records"]
    counts = [
        [len({F(r[key][j]) for r in old}) for j in range(2)]
        for key in ("binary64", "ratios")
    ]
    require(len(old) == 4 and counts == [[1, 1], [4, 4]], "retain precision collapse")
    record(
        "early_tiny",
        TINY,
        DISTINCT,
        False,
        "binary64",
        {"run": EARLY_RUN, "distinct_per_port_binary64_decimal55": counts},
    )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    data = {k: pinned(root / k / "audit.json", v) for k, v in PINS.items()}
    hashes.update(PINS)
    maxima = cover(data["unitcover"])
    require(data["selectionwindow"]["bounds"]["cells"] == [199, 199], "slow cover")
    require(
        [r["parity"] for r in data["fastwindow"]] == [0, 1]
        and all(F(r["minsep"]) > 0 for r in data["fastwindow"]),
        "fast separation",
    )
    u = F(33, 50)
    cut = 8 * u * u * (1 - u * u) - 1
    for row in pinned(root / "boundport/audit.json", PLANES)["trials"][::2]:
        xs = [F(row["cosine_e9"] + i, 10**9) for i in (-100, 100)]
        require(
            -1 < xs[0] < xs[1] < 0 and max(abs(2 * x * x - 1) for x in xs) < cut,
            "fourth outside low pair arc",
        )
    d = data["fieldread"]
    require(
        len(d["det"]) == 8
        and min(map(F, d["det"])) > 0
        and all(F(d[k]) > 0 for k in ("peak", "phases", "min_live", "min_rail"))
        and 0 < F(d["contraction"]) < F(2, 5),
        "registered field lift",
    )
    detail = {
        "pins": PINS,
        "maximum_defect_numerators": maxima,
        "scale": 2**46,
        "discarded": "1196+242 preliminary cover double-counted wrapped wave minus. Corrected O rows 6,7 for lag -1.",
        "limit": "O(epsilon^-8) blocks at fixed mean fraction, unknown constant. Fate and pointwise residence unresolved.",
    }
    # For beta != 1 both conserved parity gradients vanish on the mode.
    # At one remove the two chart derivatives first. The replacement rows
    # include the geometric tails.
    hashes.update(BAND_PINS)
    chart = pinned(root / "powerchart/audit.json", BAND_PINS["powerchart"])
    require(0 < F(chart["power_inverse"]) < 74000, "independent chart derivatives")
    neutral = cover(
        pinned(root / "neutralband/audit.json", BAND_PINS["neutralband"]),
        (612, 349),
        49,
    )
    require(2 * F(70711, 100000) ** 2 > 1, "near arc includes one")
    witness = {
        "unitcover": PINS["unitcover"],
        "neutral": BAND_PINS,
        "outer": maxima,
        "inner": neutral,
        "scales": [2**46, 2**49],
        "replaced_rows": [88, 92],
        "discarded": detail["discarded"],
        "limit": "Nominal occupied kernel only. Continuous spectrum, nonlinear decay and stability remain separate.",
    }
    for key, value in ((AT, True), (OFF, False), (EXTRA, False)):
        add(
            "neutralband",
            RULE,
            BAND,
            "occupied homogeneous response",
            UNIT,
            key,
            value,
            witness,
            grade=KERNEL,
        )
    exposure(root, add, hashes)
    scattering(root, add, hashes)
    late_entry(root, add, hashes)
    probe_entry(root, add, hashes)
    echo(root, add, hashes)
    early_read(root, add, hashes)
    add("unitcover", RULE, GUARDS, FULL, TIME, CLAIM, False, detail, grade=GRADE)
    add(
        "fieldread",
        RULE,
        GUARDS,
        FIELD,
        TIME,
        CLAIM,
        False,
        dict(
            detail,
            field=d,
            gauge="one sign per occupied moving class after logarithmic settling",
        ),
        grade=GRADE,
    )
    add(
        "fieldread",
        NEAR,
        FAMILY,
        FIELD,
        TIME,
        CLAIM,
        False,
        dict(
            detail,
            extension="existential neighborhood only, no numerical box or adaptive retuning",
        ),
        grade=EXT,
        fact_id="fieldread_continuity",
    )


def review(check):
    return {
        "early_bound": check(
            RULE, SLOPE, obs=EARLY_OBS, prep=EARLY_PREP, grade=EXACT_READ
        ),
        "early_binary": check(RULE, ORDERS, obs=EARLY_OBS, prep=PANEL),
        "early_decimal": check(
            RULE, ORDERS, obs=EARLY_OBS, prep=PANEL, grade="Decimal55"
        ),
        "early_tiny": check(RULE, DISTINCT, obs=EARLY_OBS, prep=TINY),
        "early_all": check(
            RULE, "resolves every distinct pin pair", obs=EARLY_OBS, prep=EARLY_PREP
        ),
        "early_raw": check(
            RULE, SLOPE, obs=EARLY_OBS, prep="unprepared clocks", grade=EXACT_READ
        ),
        "early_again": check(
            RULE, "repeatable on same perturbed clock", obs=EARLY_OBS, prep=PANEL
        ),
        "early_written": check(RULE, "demonstrated write", obs=EARLY_OBS, prep=PANEL),
        "echo_exact": check(RULE, READ, obs=ECHO, prep=PATCH, grade=EXACT_READ),
        "echo_float": check(RULE, READ, obs=ECHO, prep=PATCH),
        "echo_one": check(
            RULE, READ, obs="single outer power", prep=PATCH, grade=EXACT_READ
        ),
        "echo_write": check(
            RULE, "permanent record was written", obs=ECHO, prep=PATCH, grade=EXACT_READ
        ),
        "probe_meager": check(RULE, MEAGER, obs=BASIN, prep=PROBE_ACCESS, grade=ENTRY),
        "probe_open": check(RULE, OPEN, obs=BASIN, prep=PROBE_ACCESS, grade=ENTRY),
        "probe_opposite": check(
            RULE, MEAGER, obs=BASIN, prep="opposite B parity only", grade=ENTRY
        ),
        "probe_zero": check(RULE, MEAGER, obs=BASIN, prep="zero B power", grade=ENTRY),
        "probe_incoming": check(
            RULE, MEAGER, obs=BASIN, prep="incoming scattering states only", grade=ENTRY
        ),
        "probe_probability": check(
            RULE, "zero capture probability", obs=BASIN, prep=PROBE_ACCESS, grade=ENTRY
        ),
        "entry_meager": check(RULE, MEAGER, obs=BASIN, prep=ACCESS, grade=ENTRY),
        "entry_open": check(RULE, OPEN, obs=BASIN, prep=ACCESS, grade=ENTRY),
        "entry_beam": check(
            RULE,
            MEAGER,
            obs=BASIN,
            prep="fixed occupied A, vary B beams only",
            grade=ENTRY,
        ),
        "entry_support": check(
            RULE, MEAGER, obs=BASIN, prep="fixed finite support", grade=ENTRY
        ),
        "entry_zero": check(
            RULE, MEAGER, obs=BASIN, prep="zero occupied budgets", grade=ENTRY
        ),
        "entry_probability": check(
            RULE, "zero capture probability", obs=BASIN, prep=ACCESS, grade=ENTRY
        ),
        "settle_clipped": check(
            RULE, PINS_SETTLE, obs=TRACE, prep=CLIPPED, grade=SETTLE
        ),
        "settle_capped": check(
            RULE, PINS_SETTLE, obs=APERTURE, prep=CAPPED, grade=SETTLE
        ),
        "settle_cloud": check(RULE, REMAINDER, obs=TRACE, prep=CLIPPED, grade=SETTLE),
        "settle_short": check(RULE, PINS_SETTLE, obs=TRACE, prep=CAPPED, grade=SETTLE),
        "settle_launch": check(
            RULE, "launch settles", obs=TRACE, prep=CLIPPED, grade=SETTLE
        ),
        "settle_uncapped": check(
            RULE, PINS_SETTLE, obs=APERTURE, prep="bounded stocks", grade=SETTLE
        ),
        "tube_state": check(RULE, STAYS, obs=STATE, prep=TUBE, grade=LOCAL),
        "tube_field": check(RULE, COST, obs=TRACE, prep=TUBE, grade=LOCAL),
        "tube_unbounded": check(
            RULE, STAYS, obs=TRACE, prep="unbounded drift", grade=LOCAL
        ),
        "tube_scale": check(
            RULE, COST, obs=TRACE, prep="fixed numeric tolerance .01", grade=LOCAL
        ),
        "tube_settle": check(RULE, "pins converge", obs=STATE, prep=TUBE, grade=LOCAL),
        "neutral_extra": check(RULE, EXTRA, prep=BAND, grade=KERNEL),
        "neutral_off": check(RULE, OFF, prep=BAND, grade=KERNEL),
        "neutral_chart": check(RULE, AT, prep=BAND, grade=KERNEL),
        "neutral_probe": check(RULE, OFF, prep="odd probe", grade=KERNEL),
        "neutral_near": check(NEAR, OFF, prep=BAND, grade=KERNEL),
        "neutral_decay": check(RULE, "local nonlinear decay", prep=BAND, grade=KERNEL),
    } | {
        "retention_" + name: check(rule, CLAIM, obs=obs, prep=prep, grade=grade)
        for name, rule, obs, prep, grade in (
            ("full", RULE, FULL, GUARDS, GRADE),
            ("field", RULE, FIELD, GUARDS, GRADE),
            ("extension", NEAR, FIELD, FAMILY, EXT),
            ("finite", RULE, "one finite movie", GUARDS, GRADE),
            ("center", RULE, "h at center only", GUARDS, GRADE),
            ("moving", RULE, FIELD, "moving registration", GRADE),
            ("hot", RULE, FIELD, "unverified exterior", GRADE),
            ("box", NEAR, FIELD, GUARDS, GRADE),
            ("retuned", NEAR, FIELD, "time varying budgets", EXT),
        )
    }
