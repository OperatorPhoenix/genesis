"""Conditional persistence bounds. Receipt checks do not construct a minimizer."""

from fractions import Fraction as F
from itertools import product

from .clear_wave import RULE
from .fabric_freeze import ROOT, pinned
from .stock_filter import require

PINS = {
    "groundpacket": "be0c2f29c3168f750fedac5e5737b6db4e6b6948c76403ffa76cb72ba7ab7d4b",
    "groundmotion": "51b8eee2fecd88fcf1666d79fedadfd73011d0ccd4cafb7119f77070b102a37b",
    "groundescape": "f96fd9081a11b83a0f529f0484b885dc35af9eaba6adc632d966dd73a5aca3d0",
}
GUARD = "real normalized waves, each of four timing/parity powers ≤1.1, h∈[0,1], synchronized radii [.1,.15]"
MARK = "A site power ≥10⁻⁶"
PERSIST = GUARD + ", infinitely many marks"
MIN = PERSIST + ", total power M minimal"
MOTION = MIN + ", limiting center velocity v per two native ticks"
TAIL = "unbounded support in every populated class toward that side"
ORIENT = "oriented velocity strictly below .6"
REDISTRIBUTE = "arbitrarily small two-site same-bank same-parity stock transfer, unrestricted distance and time"
DESTROY = "every minimizer admits clearing perturbations preserving all four powers"
GRADE = "conditional analytic, finite arithmetic checks"


def verify_packet(doc, root):
    dep = {k: pinned(root / k / "audit.json", v) for k, v in doc["pins"].items()}
    width = dep["weakbath"]["hzero"]
    require(
        width == 341
        and doc["cone_cap"] == width * (2 * width + 1)
        and doc["slot_cap"] == 4400000,
        "mark caps",
    )
    front = dep["sourcefront"]
    stocks = [F(hi, front["scale"]) for _, hi in front["guard"]["power"]]
    require(
        len(stocks) == 2
        and all(1 < x < F("1.1") for x in stocks)
        and sum(stocks) == F(doc["clock_upper"]) < F("2.04775"),
        "persistent upper witness",
    )
    require(
        0 < F(doc["smaller_by"]) == F(dep["powerchart"]["rows"][0]["guaranteed_power"])
        and F(dep["clearwave"]["active"]) < 14469,
        "strict bracket",
    )
    for count, radius, k, lag, price in doc["separation"]:
        require(
            lag // 2 - 1 >= (24 * k) ** 3
            and 1 + F((count - 1) * (2 * radius + 1), k) == F(price) < F("1.11"),
            "profile separation",
        )


def verify_motion(doc):
    require(
        doc["pin"] == PINS["groundpacket"] and len(doc["box"]) == 48, "motion chain"
    )
    a, b, h = F(".1"), F(".1"), F(1)
    C = F(16, 11)
    for i, row in enumerate(doc["box"]):
        l, v, u = map(F, row)
        # Check inequalities directly rather than trusting the rounding direction.
        require(
            a <= l <= 10 / (C / b + F("1.2") * (50 + 40 * min(h, F(".5"))))
            and b <= v <= 40 / (C / a**2 + 152 * F("1.2") ** 2),
            "lower radii",
        )
        for r in (a, F(".15")):
            require(
                2 * h + F("17.6") * r * r
                <= u * (C + 2 * h + 32 * (F("1.199") * r) ** 2),
                "field cap",
            )
        require(0 < u <= h and (i < 2 or u < F(".4")), "warm guard")
        a, b, h = l, v, u
    require(
        (3 * (1 - h * h) + 8 * h) / (5 * (1 + h * h))
        <= F(doc["speed"])
        == F(".9628478911"),
        "velocity cap",
    )


def verify_escape(doc):
    bound = F(doc["later_lt"])
    require(
        doc["pin"] == PINS["groundpacket"] and F(doc["spare_lt"]) == F("1e-8"),
        "remote spare",
    )
    require(
        (10000 * (bound - F(".00025")) - 1) ** 2 > 2
        and bound < F(".0005")
        and F(".36") * bound**2 < F(16, 11 * 2**20),
        "free future guard",
    )


FRONT = "97cb19e915577b0e87ef88d409ce89bae796ec0615d17f6d7708f8d075e67a45"
CAPS = GUARD + ", persistent witness with four initial stocks ≤ caps"
EXACT = GUARD + ", persistent witness with four initial stocks equal to caps"
PARETO = CAPS + ", no feasible componentwise reduction strict anywhere"
WEAK = (
    CAPS + ", no feasible reduction strict on all positive coordinates, zero caps fixed"
)
UP = "feasible set closed and upward within the cap box"
FIBER = "exact four-power fiber, fixed initial medium, wave ℓ² topology"
ESCAPE = "persistence closed nowhere dense, clearing open dense"


def order_control(cap, witnesses):
    """Compare a finite list of supplied exact witnesses, never infer unattested equality."""
    admissible = [
        v for v in witnesses if all(x <= y for x, y in zip(v, cap, strict=True))
    ]
    return {
        "exact": cap in admissible,
        "feasible": bool(admissible),
        "pareto": bool(admissible) and all(v == cap for v in admissible),
        "weak": bool(admissible)
        and all(
            any(y > 0 and x == y for x, y in zip(v, cap, strict=True))
            for v in admissible
        ),
    }


def verify_front(doc):
    require(doc["pins"] == PINS and doc["anchor"] == 344, "label anchor")
    cycle = doc["permutation"]
    for j in range(4):
        k = j
        for t in range(1, 5):
            require(cycle[k] == (3 - k if k < 2 else k - 2), "bank parity")
            k = cycle[k]
            require((k == j) == (t == 4), "label period")
    # Synthetic order control only. No physical feasibility is inferred for grid vectors.
    witnesses = {(1, 3, 0, 0), (2, 1, 0, 0), (3, 1, 1, 1)}
    grid = {v: order_control(v, witnesses) for v in product(range(4), repeat=4)}
    require(
        [len(grid)]
        + [sum(w[k] for w in grid.values()) for k in ("feasible", "weak", "pareto")]
        == doc["controls"],
        "frontier counts",
    )
    require(all(w["exact"] for w in grid.values() if w["pareto"]), "attained minima")
    require(
        grid[2, 2, 0, 0]
        == {"feasible": True, "weak": True, "pareto": False, "exact": False},
        "capacity is not equality",
    )


COST = "d63b89e90e2e59c048a9c898d5d6f5a55ad946922dab5a56aff44ade094c9143"
FRAMES = "e552a80dbdb624106e68d30a3148854d4b84f99772e8dc940979ac35a0ebde1f"
BLOCK = (
    GUARD
    + ", populated class, after tick 48, L=2R+1 walks, ≥.999 class power in each endpoint radius-R window"
)
MOVING = (
    BLOCK + ", eventual consecutive blocks, tight about center with limiting velocity v"
)
LOSS = "absolute sum of trapezoidal normalized rail currents ≤ sum of class-weighted diagonals − .0012/L"
SPEED = "|v|≤liminf mean diagonal − .0012/L²"
WINDOW = "stored native body frames, scalar field reconstructed between even ticks"


def verify_cost(doc, raw):
    require(doc["pin"] == PINS["groundmotion"], "motion dependency")
    require((F(".27") * F(".99") - F(".2")) ** 2 > F(".004"), "small channel")
    for row in doc["rows"]:
        L = 2 * row["R"] + 1
        price = F(".0012") / L**2
        require(
            F(row["loss"]) == price
            and F(row["speed"]) + price == F(".9628478911")
            and F(row["light"]) == price / F("1.6"),
            "block cost",
        )
    post = set()
    accepted = set()
    require(len(raw["rows"]) == 192, "frame panel")
    for w in raw["rows"]:
        require(
            w["identity"] < 2e-15 and w["wave_error"] < 2e-15, "trapezoidal current"
        )
        require(w["eligible"] == (min(w["mass"]) >= 0.999), "endpoint stock")
        if 2 * w["t"] < 48:
            continue
        key = (w["name"], w["parity"], w["R"], w["t"])
        post.add(key)
        if not w["eligible"]:
            continue
        accepted.add(key)
        L = 2 * w["R"] + 1
        require(
            w["defect"] >= 0.004 / L and w["mean_c"] - w["v"] >= 0.0012 / L**2,
            "eligible deficit",
        )
    require(len(post) == 32 and len(accepted) == 8, "keep stock rejects")
    return dict(raw, post_blocks=len(post), accepted_blocks=len(accepted))


DECISION = "750c110e795947a805287c5461c5bcef68c537215bd1ea297324475597969f8b"
SCALAR = GUARD + ", rational upper bound on total stock"
VECTOR = (
    GUARD + ", rational vector caps, union of four cyclic time orientations per query"
)
QUERY = "H+1 distinct marked ticks in [0,T(H)], one site each, parity-preserving compressed cones"
IFF = "persistent launch exists iff the finite query succeeds for every integer H≥1"
FAIL = "one infeasible query excludes persistence, uniformly at most 6000000H+341 marked ticks"
LOWER = "dovetail failed queries to approximate scalar M from below"


def decision_price(H):
    """Size and analytic price only. Never allocate the query domain."""
    require(type(H) is int and H >= 1, "positive integer H")
    k = 10**23 * (H + 341)
    D = 344 + 2 * (24 * k) ** 3
    T = H * D
    m = 6000000
    require((D - 341) // 2 - 1 >= (24 * k) ** 3, "free lag")
    require(F(m * 341 * (m * H + 341), k) < F(1, 10000), "sparse propagation")
    require(m * F(9, 10000) ** 2 > F("4.4") * (1 + F(m - 1, k)), "separated samples")
    return {"H": H, "D": D, "T": T, "width": 2 * T + 2 + H * (2 * T + 3)}


def verify_decision(doc):
    require(doc["pin"] == FRONT and doc["marks"] == 6000000, "decision owner")
    require(
        doc["sites"] == 4400000 * 341 * 683
        and 4 * F("4.4") * doc["sites"] < doc["marks"] ** 2,
        "insertion support",
    )
    require(
        doc["horizons"] == [decision_price(h) for h in (1, 2, 10, 100, 14468)],
        "query price",
    )


def claims():
    for label, prep in (("total", SCALAR), ("vector", VECTOR)):
        yield "decision_" + label, prep, QUERY, IFF
        yield "decision_failed_" + label, prep, QUERY, FAIL
    yield "decision_lower", SCALAR, "all rational thresholds", LOWER
    yield "motion_block", BLOCK, "trapezoidal current", LOSS
    yield "motion_speed", MOVING, "limiting speed", SPEED
    yield (
        "motion_field",
        MOVING + ", |v|≥.6",
        "class-weighted field",
        "liminf time mean ≥.00075/L²",
    )
    yield "front_caps", CAPS, "componentwise order", UP
    yield (
        "front_attain",
        PARETO,
        "initial labels at four-tick anchors and even translations",
        "all minimal vectors attained exactly",
    )
    yield (
        "front_motion",
        PARETO,
        "quotient by translations",
        "tight persistent representative recurrent modulo translation with limiting speed",
    )
    yield (
        "front_restore",
        WEAK,
        "persistent launch, total redistribution <10⁻⁸ to at most four remote same-class sites",
        "arbitrarily small clearing changes at fixed four powers, no radius or time bound",
    )
    yield "front_fiber", WEAK, FIBER, ESCAPE
    yield (
        "ground_min",
        GUARD,
        MARK,
        "infimum M of persistent total power attained, .00004<M<2.04775",
    )
    yield "ground_below", GUARD + ", fixed cap <M", MARK, "uniform bound on mark count"
    yield (
        "ground_windows",
        PERSIST,
        "any A<M",
        "some fixed finite radius contains more than A stock at arbitrarily late times",
    )
    yield (
        "ground_tight",
        MIN,
        "after first mark",
        "uniform wave tightness modulo translations",
    )
    yield (
        "ground_recur",
        MIN,
        "quotient by translations",
        "a recurrent representative with limiting speed exists",
    )
    yield "ground_speed", MOTION, "limiting velocity", "|v|≤.9628478911 sites per walk"
    yield "ground_tail", MOTION, ORIENT, TAIL
    yield "ground_escape", MIN, REDISTRIBUTE, DESTROY


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    docs = {k: pinned(root / k / "audit.json", pin) for k, pin in PINS.items()}
    verify_packet(docs["groundpacket"], root)
    verify_motion(docs["groundmotion"])
    verify_escape(docs["groundescape"])
    docs["stockfrontier"] = pinned(root / "stockfrontier/audit.json", FRONT)
    verify_front(docs["stockfrontier"])
    hashes["stockfrontier"] = FRONT
    docs["stockdecision"] = pinned(root / "stockdecision/audit.json", DECISION)
    verify_decision(docs["stockdecision"])
    hashes["stockdecision"] = DECISION
    cost = pinned(root / "motioncost/audit.json", COST)
    frames = verify_cost(
        cost, pinned(ROOT / "work/geodesic_lab/natural/motion_cost.json", FRAMES)
    )
    hashes.update(motioncost=COST, motion_cost_native=FRAMES)
    docs["motioncost"] = cost
    add(
        "motion_cost_native",
        RULE,
        WINDOW,
        "endpoint stock",
        "80 walks",
        "8 of 32 distinct post-warm blocks qualify",
        True,
        frames,
        grade="finite saved frames",
        fact_id="motion_panel",
    )
    hashes.update(PINS)
    for name, p, o, key in claims():
        source = "stockfrontier" if name.startswith("front_") else "groundpacket"
        if name.startswith("decision_"):
            source = "stockdecision"
        if name.startswith("motion_"):
            source = "motioncost"
        if name in ("ground_recur", "ground_speed", "ground_tail"):
            source = "groundmotion"
        if name == "ground_escape":
            source = "groundescape"
        add(
            source,
            RULE,
            p,
            o,
            "L walks" if name == "motion_block" else "unbounded forward time",
            key,
            True,
            dict(
                docs[source],
                limit="No value of M, minimizing launch, periodicity, fixed perturbation radius or disruption deadline supplied.",
            ),
            grade=GRADE,
            fact_id=name,
        )


def review(check):
    rows = {
        name: check(RULE, k, prep=p, obs=o, grade=GRADE) for name, p, o, k in claims()
    }
    rows["motion_panel"] = check(
        RULE,
        "8 of 32 distinct post-warm blocks qualify",
        prep=WINDOW,
        obs="endpoint stock",
        grade="finite saved frames",
    )
    for name, p, o, k in [
        ("decision_once", SCALAR, QUERY, "one finite success establishes persistence"),
        (
            "decision_phase",
            GUARD + ", rational vector caps, one time orientation",
            QUERY,
            FAIL,
        ),
        ("decision_fixed", EXACT, QUERY, IFF),
        (
            "decision_rate",
            SCALAR,
            "all rational thresholds",
            "effective upper convergence rate for M",
        ),
        ("motion_partial", GUARD, "trapezoidal current", LOSS),
        ("motion_chord", BLOCK, "uncorrected site centroid", LOSS),
        ("motion_sparse", BLOCK + ", sparse returns only", "limiting speed", SPEED),
        ("motion_single", BLOCK, "limiting speed", SPEED),
        ("front_exact", EXACT, "componentwise order", UP),
        (
            "front_strict",
            WEAK,
            "componentwise order",
            "every feasible witness saturates every cap",
        ),
        ("front_prob", WEAK, FIBER, "persistence has probability zero"),
        ("front_inside", CAPS, FIBER, ESCAPE),
        (
            "front_slack",
            PARETO,
            "nearby four-power slack",
            "uniform vector slack bound",
        ),
        ("ground_value", GUARD, MARK, "M=2.04775"),
        (
            "ground_deadline",
            GUARD + ", fixed cap <M",
            MARK,
            "uniform last mark deadline",
        ),
        (
            "ground_stationary",
            MIN,
            "laboratory frame",
            "every minimizer repeats exactly",
        ),
        ("ground_boundary", MOTION, "oriented velocity equal to .6", TAIL),
        ("ground_unsettled", MIN, ORIENT, TAIL),
        ("ground_local", MIN, "two prescribed nearby sites", DESTROY),
        ("ground_generic", PERSIST, REDISTRIBUTE, DESTROY),
    ]:
        rows[name] = check(RULE, k, prep=p, obs=o, grade=GRADE)
    return rows
