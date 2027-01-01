"""Conditional dispersion predictions. Benchmark units do not set the clock."""

import hashlib
from fractions import Fraction as F
from math import ceil

import numpy as np

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE
from .stock_filter import require

PIN = "5fbe7d28a70bc468f67f1ccfa3b9ef86ff1832d8bfbbc2ab7cb118d76e0419ce"
RULE = "positive pre-caustic cos ω=cos θ cos q, Ω=ω−qv, b=atan(4/3)"
PREP = "one independently supplied common speed u, v=.338u, common frame, linear light, same clock ratio for both transitions, no other shifts"
OBS = "phase ratio divided by sqrt(1−.338²) minus one"
CLAIMS = {
    "carrier": ("carrier [0,b]", "negative at u=1 and positive at u=.6"),
    "point": (
        "infinitesimal transition at b",
        "negative at u=1 and exactly zero at u=.6",
    ),
    "curvature": (
        "one clock calibrated by zero-speed curvature alone",
        "strictly negative for nonzero width in [0,b], zero for a point at its own band speed",
    ),
}


def verify():
    base = ROOT / "work/geodesic_correspondence/clockratio"
    doc = pinned(base / "audit.json", PIN)
    pins = doc["pins"]
    engine = pinned(
        ROOT / "work/geodesic_lab/natural/clock_ratios.json",
        pins["engine/clock_ratios.json"],
    )
    require(
        hashlib.sha256((base / "plan.txt").read_bytes()).hexdigest()
        == engine["plan"]
        == pins["clockratio/plan.txt"],
        "plan",
    )
    scale = doc["scale"]

    def match(interval, value):
        lo, hi = interval
        require(
            lo <= hi
            and max(abs(F(x, scale) - F(value)) for x in interval) < F(1, 10**24),
            "forward match",
        )

    for key, case in zip(("carrier", "point"), engine["cases"][:2], strict=True):
        row = doc["predictions"][key]
        match(row["R"], case["sec2"])
        match(row["K"], case["quartic"])
        for label, p in case["predictions"].items():
            for field, own in (
                ("phase", "transition"),
                ("excess", "doppler"),
                ("u", "u"),
            ):
                match(row[label][field], p[own])
            lo, hi = row[label]["excess"]
            if key == "point" and label != "lattice":
                require(
                    lo <= 0 <= hi and F(p["doppler"]) == 0 and F(p["u"]) == F(3, 5),
                    "point null",
                )
            else:
                require(lo > 0 if label == "band" else hi < 0, "direction")
    # Read the post-freeze comparison only after all six checks.
    pinned(base / "benchmarks.json", pins["clockratio/benchmarks.json"])
    return pins


METRIC_PIN = "5cc2b16f4b34421e3f9236c2e393ddff34ae2dc0f231d72e59b5804b2d99aaea"
RAY = "linear positive band, stationary prescribed smooth B>0, sin θ=mB<1, fixed coordinates"
PROFILE = "B=.55+.17 tanh x, x0=−.25, positive initial q, cut .75"


def metric_claims():
    yield (
        "family",
        "static diagonal metrics matching two distinct squared timelike speeds per position on connected interval",
        "coordinate-time paths",
        "u²=1−κB² and A proportional to B/u, κ unresolved by paths alone",
        GRADE,
    )
    yield (
        "band",
        "single m, q=±π/2 calibration and infinitesimal transition at fixed v",
        "local metric",
        "κ=m², different positive m select different speeds",
        GRADE,
    )
    yield (
        "turn",
        PROFILE + ", m=1, offset .85",
        "forecast of turn before detector",
        "false, crosses before turn in (.769,.771) and crosses back",
        GRADE,
    )
    yield (
        "travel",
        PROFILE + ", m=1 and .65",
        "first crossing at offsets 0,.4,.85",
        "strictly increasing times for each, .65 transmits at .85",
        GRADE,
    )
    yield (
        "finite",
        PROFILE + ", offset .85, L=256",
        "power beyond detector at 7.5",
        "between .051 and .052 for m=1 and above .999 for m=.65",
        "finite archived sample",
    )


def verify_metric():
    base = ROOT / "work/geodesic_correspondence/clockmetric"
    doc = pinned(base / "audit.json", METRIC_PIN)
    pins = doc["pins"]
    natural = ROOT / "work/geodesic_lab/natural"
    pulse = pinned(natural / "clock_packet.json", pins["engine/clock_packet.json"])
    turns = pinned(natural / "clock_turn.json", pins["engine/clock_turn.json"])
    require(
        hashlib.sha256((base / "plan.txt").read_bytes()).hexdigest()
        == turns["plan"]
        == pins["clockmetric/plan.txt"]
        and pins["clockratio/audit.json"] == PIN,
        "metric freeze",
    )
    errors = [
        max(ceil(1e9 * row["levels"][level]["max_errors"][0]) for row in pulse["rows"])
        for level in ("128", "256", "512")
    ]
    require(
        errors == doc["packet_max_ceil_e9"]
        and all(row["metric_error"] < 2e-12 for row in pulse["rows"]),
        "ray sample",
    )
    seen = {(r["m"], r["delta"]): r for r in turns["rows"]}
    for i, m in enumerate((1, 0.65)):
        previous = 0
        for key in ("0", ".4", ".85"):
            row = seen[m, float(key)]
            lo, hi = doc["trip_1_then_065"][key][i]
            require(previous < lo < row["crossings"][0] * doc["scale"] < hi, "crossing")
            previous = hi
    heavy, light = seen[1, 0.85], seen[0.65, 0.85]
    require(
        doc["profile_at_detector"][1] < doc["cutoff"][0]
        and doc["before_detector_prediction"] is False
        and turns["checks"]["turn_before_cut"] is False
        and 0.769 < heavy["turn_x"] < 0.771
        and heavy["crossings"][0] < heavy["turns"][0] < heavy["crossings"][1]
        and light["turn_x"] is None,
        "holdout miss",
    )
    require(
        0.051 < heavy["packets"]["256"]["end"][2] < 0.052
        and light["packets"]["256"]["end"][2] > 0.999,
        "finite power",
    )
    return pins


LIGHT_PIN = "32724addda2baecbb3b9a63d1200f1a493923a25ed4431d9473a60a272b7536c"
LIGHT = "same-band sidebands, 0<θ<π/2, u=cos θ, common β in (0,1), positive near roots on monotone branches"
READ = "symmetric admissible transition, equal rest splitting both directions, local common carrier references, no recoil"
LIGHT_CASES = {
    "width": (
        READ + ", fixed midpoint",
        "directional ratio minus β",
        "positive and strictly increasing with splitting, one common speed refit cannot remove both",
        "different speed per width",
    ),
    "grid": (
        READ + ", β=.2,.5 and tan²θ=1/16,1/10,16/9 in order, widths .01,.001",
        "raw and joint signs",
        "raw negative, joint −−+ and −++ at both widths",
        "unequal directional splittings",
    ),
    "error": (
        READ + ", same twelve pinned cases",
        "absolute joint remainder after quadratic term",
        "below 2.477e−8 at .01 and 2.475e−12 at .001",
        "arbitrary widths",
    ),
}


def verify_light():
    base = ROOT / "work/geodesic_correspondence/clocklight"
    doc = pinned(base / "audit.json", LIGHT_PIN)
    pins = doc["pins"]
    source = pinned(
        ROOT / "work/geodesic_lab/natural/clock_light.json",
        pins["engine/clock_light.json"],
    )
    require(
        hashlib.sha256((base / "plan.txt").read_bytes()).hexdigest()
        == source["plan"]
        == pins["clocklight/plan.txt"]
        and pins["clockratio/audit.json"] == PIN,
        "sideband pins",
    )
    scale = doc["scale"]
    readings = {}
    for row, src in zip(doc["rows"], source["rows"], strict=True):
        b, t, w = map(F, (row["beta"], row["tan2"], row["w"]))
        require(
            b == F(src["beta"])
            and w == F(src["width"])
            and abs(t - F(src["T"])) < F("1e-30"),
            "same setting",
        )
        for k, name in (
            ("plus", "plus"),
            ("minus", "minus"),
            ("product", "joint"),
            ("directed", "directed"),
            ("raw", "raw"),
        ):
            lo, hi = row[k]
            require(
                lo - 10**9 <= F(src[name]) * scale <= hi + 10**9,
                "rounded forward comparison",
            )
            if k in ("plus", "minus"):
                require(
                    0 < lo <= F(src[name]) * scale <= hi
                    and hi - lo <= 2 * scale // 10**29,
                    "root enclosure",
                )
        g = 1 - b * b
        a = b * b * ((9 + 6 * b * b) * t - g) / (24 * g * g)
        d = b * t * (1 + 3 * b * b) / (6 * g)
        for k, val in (("coeff_product", a), ("coeff_directed", d)):
            require(row[k][0] <= val * scale <= row[k][1], "series coefficient")
        remainder = max(abs(F(z, scale) - w * w * a) for z in row["product"])
        require(
            remainder < (F("2.477e-8") if w == F(".01") else F("2.475e-12")),
            "finite error",
        )
        require(
            row["raw"][1] < 0
            and row["directed"][0] > 0
            and min(a * z for z in row["product"]) > 0,
            "signs",
        )
        readings[b, t, w] = row["directed"]
    for b in (F(".2"), F(".5")):
        for t in (F(1, 16), F(1, 10), F(16, 9)):
            require(
                readings[b, t, F(".001")][1] < readings[b, t, F(".01")][0],
                "strict increase",
            )
    return pins


BEAT_PIN = "0427df3dc2c2c0a278fce828d3b051f66bdc1eec4114ad341d297b02b2b5511e"
BEAT = "negative 23-register periodic 12, synchronized quiet references, blank B, prescribed full phase pattern"
BEAT_CASES = {
    "delay": (
        "zero offset, n≥1, first flash at 2n+1, target power factor 1+e",
        "necessary excess",
        "e≤z/(1−z), z=π²/(18(n+1)²), arbitrary finite delay by shrinking e",
        GRADE,
        "fixed positive margin for arbitrary delay",
    ),
    "timing": (
        "e=2e−6, n=64,176 both directions and offsets, stress n=177 unshifted",
        "first field event",
        "offset zero at 2n+1 site zero and shifted silent through read in primary runs, stress preempted at tick 1",
        "finite archived sample",
        "arbitrary phase and aperture",
    ),
    "read": (
        "binary64 paired offsets, both directions, B at site 1 tick 2n+3",
        "normalized power contrast relative error",
        "positive contrast with −1% to −.6% error at 64 and +21% to +22% at 176",
        "finite archived sample",
        "moving spectrometer",
    ),
}


def verify_beat():
    base = ROOT / "work/geodesic_correspondence/beatflash"
    doc = pinned(base / "audit.json", BEAT_PIN)
    pins = doc["pins"]
    root = ROOT / "work/geodesic_lab/natural"
    replay = pinned(root / "beatflash.json", pins["engine/beatflash.json"])
    require(
        hashlib.sha256((base / "plan.txt").read_bytes()).hexdigest()
        == replay["plan"]
        == pins["beatflash/plan.txt"],
        "beat plan",
    )
    path = root / "beatflash.npz"
    require(
        hashlib.sha256(path.read_bytes()).hexdigest()
        == replay["raw_sha256"]
        == pins["engine/beatflash.npz"],
        "beat archive",
    )
    h = F(2, 10**6 * 2**20)
    contrast = F(4, 5) * h * (1 - 2 * h) * (2 + h) / (1 + h * h) ** 2
    require(
        doc["increase"][0] <= contrast * doc["scale"] <= doc["increase"][1],
        "ideal contrast",
    )
    seen = {}
    with np.load(path, allow_pickle=False) as hist:
        require(len(hist.files) == len(doc["trials"]) == 10, "panel size")
        for case in doc["trials"]:
            n, i, m = case["n"], case["direction"], case["offset_steps"]
            state = hist[f"n{n}_i{i}_offset{m}"]
            hits = np.argwhere(state[:, :, 22] > 0).tolist()
            require(
                state.shape == (2 * n + 4, 12, 23) and state[:, :, :22].min() > 0.0274,
                "beat guard",
            )
            if n == 177:
                require(hits == [[1, 6 - i], [355, 0]], "stress")
                continue
            require(hits == ([] if m else [[2 * n + 1, 0]]), "primary")
            b = state[-1, 1, 8:16]
            signals = (b[4::2] - b[5::2]) / (b[0] - b[1])
            seen[n, i, m] = float(signals @ signals / (replay["rho"] / 2) ** 2)
    for n in (64, 176):
        for i in (1, -1):
            err = (seen[n, i, 0] - seen[n, i, 1]) / float(contrast) - 1
            require(
                -0.01 < err < -0.006 if n == 64 else 0.21 < err < 0.22, "finite read"
            )
    return pins


DYNAMIC_PIN = "e84ddf222b52e58efef9a5de05945297f4e05e7374182f6372c76b00f52de140"
DYNAMIC = "prescribed smooth 0<b<1 on connected spacetime rectangle, a²=1−b², single pre-fold Hamiltonian rays in fixed coordinates"


def dynamic_claims():
    yield (
        "labels",
        "b=mB for distinct positive m, nonzero temporal gradient and common nonzero interior velocity",
        "coordinate acceleration",
        "distinct at same event and tangent",
        GRADE,
        "static B",
    )
    yield (
        "partners",
        "distinct bands, matched accelerations at two distinct shared interior velocities per event",
        "possible partners",
        "a²=f(t)/g(x), b₂²=b²/(1+λf), constant λ with both bands admissible",
        GRADE,
        "one speed only",
    )
    yield (
        "diagonal",
        "smooth positive static or dynamic diagonal metric, agreement on open timelike speed intervals",
        "metric existence",
        "equivalent to ∂xt log a=0",
        GRADE,
        "unrestricted off-diagonal metrics",
    )
    yield (
        "lapse",
        "u=a and lapse proportional to b/a, H=∂t log(b/a)",
        "metric minus ray acceleration",
        "−2b²v(1−v²/a²)H, null agreement alone insufficient",
        GRADE,
        "free choice of lapse",
    )
    yield (
        "sample",
        "20 fixed linear launches, scales 128,256,512, seven samples through t=1.5",
        "maximum packet errors",
        "all center errors decrease, seven current errors fail strict decrease, small mixed negative speed split unresolved",
        "finite archived sample",
        "generic asymptotic convergence",
    )


def verify_dynamic():
    doc = pinned(
        ROOT / "work/geodesic_correspondence/dynamiccone/audit.json", DYNAMIC_PIN
    )
    data = pinned(
        ROOT / "work/geodesic_lab/natural/dynamic_cone.json",
        doc["pins"]["engine/dynamic_cone.json"],
    )
    rows = {(r["profile"], r["parameter"], r["launch"]): r for r in data["rows"]}
    require(len(rows) == doc["cases"] == 20, "dynamic profiles")
    failures = []
    peaks = []
    for key, row in rows.items():
        profile, _, v = key
        ray = np.array(row["x_v_ray"])
        metric = np.array(row["x_v_metric"])
        if profile == "time":
            require(
                np.ptp(row["q_ray"]) < 1e-12
                and abs(metric[-1, 1]) < abs(ray[-1, 1]) < abs(v)
                and metric[-1, 1] * v > 0,
                "temporal shift",
            )
        if profile == "static" or abs(v) == 1:
            require(np.max(abs(ray - metric)) < 1e-10, "static or null control")
        if profile == "paired":
            require(
                np.max(abs(ray - rows[profile, 0, v]["x_v_ray"])) < 1e-10,
                "exceptional paths",
            )
        errors = np.array(
            [
                np.max(
                    abs(
                        np.array(row["levels"][str(level)]["x_current_q_normerror"])[
                            :, :2
                        ]
                        - ray
                    ),
                    axis=0,
                )
                for level in (128, 256, 512)
            ]
        )
        require(np.all(np.diff(errors[:, 0]) < 0), "center refinement")
        peaks.append(errors[:, 0])
        if not np.all(np.diff(errors[:, 1]) < 0):
            failures.append(list(key))
    require(
        np.ceil(np.max(peaks, axis=0) * 1e9).tolist() == doc["max_center_e9"]
        and failures == doc["nondecreasing_current"]
        and len(failures) == 7,
        "sampled errors",
    )
    for v in (0.4, -0.4):
        require(
            abs(rows["time", 1, v]["x_v_ray"][-1][1])
            < abs(rows["time", 0.65, v]["x_v_ray"][-1][1]),
            "label ordering",
        )
    left = [rows["mixed", m, -0.4] for m in (1, 0.65)]
    gap = abs(left[0]["x_v_ray"][-1][1] - left[1]["x_v_ray"][-1][1])
    require(
        all(
            abs(
                r["levels"]["512"]["x_current_q_normerror"][-1][1] - r["x_v_ray"][-1][1]
            )
            > gap
            for r in left
        ),
        "unresolved velocity split",
    )
    return doc["pins"]


def register(add, hashes):
    dynamic = verify_dynamic()
    hashes["dynamiccone"] = DYNAMIC_PIN
    for key, prep, obs, claim, grade, _ in dynamic_claims():
        add(
            "dynamiccone",
            DYNAMIC,
            prep,
            obs,
            "specified profiles",
            claim,
            True,
            {
                "pins": dynamic,
                "limit": "Prescribed profiles. No autonomous sourcing, empirical identification or moving detector inferred.",
            },
            grade=grade,
            fact_id="dynamic_" + key,
        )
    beat = verify_beat()
    hashes["beatflash"] = BEAT_PIN
    for key, (prep, obs, claim, grade, _) in BEAT_CASES.items():
        add(
            "beatflash",
            BEAT,
            prep,
            obs,
            "specified delay",
            claim,
            True,
            {
                "pins": beat,
                "limit": "Prepared ring only. No sustained contrast or mobile measurement inferred.",
            },
            grade=grade,
            fact_id="beat_" + key,
        )
    light = verify_light()
    hashes["clocklight"] = LIGHT_PIN
    for key, (prep, obs, claim, _) in LIGHT_CASES.items():
        add(
            "clocklight",
            LIGHT,
            prep,
            obs,
            "specified domain",
            claim,
            True,
            {
                "pins": light,
                "limit": "Conditional forward comparison only. No physical readout or laboratory identification.",
            },
            grade=GRADE,
            fact_id="light_" + key,
        )
    metric = verify_metric()
    hashes["clockmetric"] = METRIC_PIN
    for key, prep, obs, claim, grade in metric_claims():
        add(
            "clockmetric",
            RAY,
            prep,
            obs,
            "specified domain",
            claim,
            True,
            {
                "pins": metric,
                "limit": "Prescribed linear medium. No native source, universal front or infinite packet transmission inferred.",
            },
            grade=grade,
            fact_id="metric_" + key,
        )
    pins = verify()
    hashes["clockratio"] = PIN
    for name, (setup, claim) in CLAIMS.items():
        add(
            "clockratio",
            RULE,
            PREP + ", " + setup,
            OBS,
            "specified speed",
            claim,
            True,
            {
                "pins": pins,
                "limit": "Conditional only. Point clocks at their own band speed are degenerate. No gap assignment, native identification or significance from quoted units.",
            },
            grade=GRADE,
            fact_id="clock_" + name,
        )


def review(check):
    result = {}
    for name, (setup, claim) in CLAIMS.items():
        result["clock_" + name] = check(
            RULE, claim, prep=PREP + ", " + setup, obs=OBS, grade=GRADE
        )
        result["wrong_clock_" + name] = check(
            RULE,
            claim,
            prep="speed fitted separately at the test velocity, " + setup,
            obs=OBS,
            grade=GRADE,
        )
    for key, prep, obs, claim, grade in metric_claims():
        result["metric_" + key] = check(RAY, claim, prep=prep, obs=obs, grade=grade)
        result["wrong_metric_" + key] = check(
            RAY, claim, prep="universal physical interpretation", obs=obs, grade=grade
        )
    for key, (prep, obs, claim, bad) in LIGHT_CASES.items():
        result["light_" + key] = check(LIGHT, claim, prep=prep, obs=obs, grade=GRADE)
        result["wrong_light_" + key] = check(
            LIGHT, claim, prep=bad, obs=obs, grade=GRADE
        )
    for key, (prep, obs, claim, grade, bad) in BEAT_CASES.items():
        result["beat_" + key] = check(BEAT, claim, prep=prep, obs=obs, grade=grade)
        result["wrong_beat_" + key] = check(BEAT, claim, prep=bad, obs=obs, grade=grade)
    for key, prep, obs, claim, grade, bad in dynamic_claims():
        result["dynamic_" + key] = check(
            DYNAMIC, claim, prep=prep, obs=obs, grade=grade
        )
        result["wrong_dynamic_" + key] = check(
            DYNAMIC, claim, prep=bad, obs=obs, grade=grade
        )
    return result
