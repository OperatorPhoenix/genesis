"""Separate effective responses, elementary spectra and conditional rank prices."""

import hashlib
from fractions import Fraction as F
from math import ceil, isqrt

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE
from .sign_gate import OUT, require

PINS = {
    "jointscale": "fecca5ca5ceb5deb71b193a644b3af39ab0b1d322b1f402dcfb6daf2ba45fa09",
    "bulkphase": "98f6b6e8fa730f31c1047df62e0dca728d28369f427e9e29968a2d8ed47713c6",
    "framephase": "2bf5f9523029a320b6071a1117e222938779632e4df70370047c85d722bb5373",
    "commonimpulse": "b03b82b81ecb4a64e5afa0ff5177f68d40c5d7a05635da8f99c8f5abf889af3f",
    "phasebranch": "5d2a3e5f933d66c6394f2ac2a65e16abf574d5d29dd6072a0727bb3f133dc8c8",
}
BAND = "finite Laurent dispersion, real regular curved arcs, common cell and time, unwrapped phase with common conversion"
MATCH = "exact ω₂(λp+c)=λω₁(p)+d on an open arc with positive λ"


def claims():
    boxes = "retrospective external comparators only, componentwise reported uncertainty boxes"
    yield (
        "jointscale",
        "binding",
        boxes,
        "H and Mu frequencies proportional to reduced masses with one common fitted factor",
        "observed Mu/H divided by predicted ratio minus one",
        "strictly between 8.55e−8 and 9.38e−8 throughout boxes",
        "independent species corrections or joint statistical confidence",
    )
    yield (
        "jointscale",
        "magnetic",
        boxes,
        "absolute electron g/2 minus one compared with α/(2π) alone",
        "reported anomaly minus leading term",
        "between −1.758e−6 and −1.757e−6",
        "higher order prediction",
    )
    yield (
        "jointscale",
        "gravity",
        boxes,
        "electron and proton with unit elementary charge magnitudes",
        "gravitational to electrostatic force magnitude ratio",
        "target between 4.407e−40 and 4.409e−40",
        "native gravity identification",
    )
    bulk = (
        BAND
        + ", common explicit rank r, D=2 or 3, unit projected ranges including diagonals"
    )
    setup = (
        MATCH
        + ", λ=P/Q>1 reduced, open full-dimensional regular momentum and velocity patches"
    )
    yield (
        "bulkphase",
        "bulk",
        bulk,
        setup,
        "necessary rank",
        "2(D+1)^(D+1) P^D Q ≤ D^D r^(D+1)",
        "one direction sampled in D dimensions",
    )
    yield (
        "bulkphase",
        "integer",
        bulk,
        setup + ", calibrated ratio in the same one, five or relative .001 windows",
        "retrospective necessary rank by stabilizer divisors",
        "2D 80973,8832,256 and 3D 105600,10882,344 respectively",
        "unverified common cell or cycle",
    )
    panel = "square orbits of (25,0),(24,7),(20,15) at 2 atan(1/L), L=20 or 200"
    yield (
        "framephase",
        "orbit",
        "planar Laurent support in [−1,1]² at fixed temporal phase",
        panel,
        "center reconstruction",
        "exact with absolute weight sums about 1489.9825 and 2160409129.05 respectively",
        "arbitrary spatial support",
    )
    yield (
        "framephase",
        "chord",
        "unitary r-dimensional symbol with determinant det(λI−U) of spatial support in [−1,1]²",
        panel + ", common unit λ and price K",
        "largest nearest eigenvalue chord",
        "at least |det(λI−U(0))|/(2^(r−1)K)",
        "only individual entries have small support",
    )
    yield (
        "framephase",
        "folded",
        "follow-up ten-rail swap and reflection, a=[2(cos x+cos y)+cos x cos y]/8",
        "compare axis with diagonal at radius r",
        "axis minus diagonal in a",
        "r⁶/3840 + O(r⁸), radial through order four",
        "exact continuous isotropy",
    )
    yield (
        "framephase",
        "generator",
        "finite constant-weight phase actions plus affine term on regular Laurent bands with locally invertible full velocity maps",
        "open velocity patch, nonsingular total Hessian, linear spacetime generators up to affine endpoint terms",
        "continuous linear spacetime symmetry",
        "no nonzero infinitesimal generator",
        "discrete lattice symmetries",
    )
    yield (
        "commonimpulse",
        "action",
        "smooth local L(v,b), positive inertia, fixed label, connected open rectangle",
        "same acceleration at matched velocities, independent temporal and spatial gradients, dense response",
        "actions",
        "L₂=λL₁+cv−d for constants λ>0,c,d",
        "static paths alone",
    )
    yield (
        "commonimpulse",
        "recoil",
        "unprobed occupied negative 23 sameclock, exact two-stock reset and restored receiver",
        "free incident including companion and outgoing signed velocity measures divided by added power, first clearance then filter limit, common weakly continuous leading impulse strictly increasing in signed velocity at fixed stocks, negligible scaled remainder, only receiver terms otherwise",
        "conservation",
        "excluded, loss per added stock >4.41810e−7 c for strong slope c>0 in ordered limit",
        "absolute speed only",
    )
    yield (
        "phasebranch",
        "ratio",
        BAND,
        MATCH,
        "reduced scale",
        "λ=P/Q, PQ≤min(w₁d₂,w₂d₁) for irreducible exponent spans",
        "approximate response",
    )
    yield (
        "phasebranch",
        "rank",
        BAND,
        MATCH + ", unequal scales in same explicit range R step of rank r",
        "necessary rank",
        "8PQ≤Rr²",
        "nonlinear bound states",
    )
    yield (
        "phasebranch",
        "phase",
        BAND,
        "finite constant real combination of comoving phases on open velocity interval",
        "exact massive square-root phase plus affine term",
        "excluded for nonzero massive coefficient",
        "derivative in a continuous label",
    )
    yield (
        "phasebranch",
        "sieve",
        BAND,
        MATCH
        + ", calibrated inverse curvature ratio in supplied one, five or relative .001 intervals, common explicit range one",
        "necessary rank by central criterion",
        "at least 36157, 3336, 122 respectively",
        "uncalibrated mass identification",
    )


def verify_frame(doc):
    digest = "6005ca858160babc6d39988ee4cc2919f40dd6329f96c08ee8aa53cb691de363"
    source = pinned(OUT / "frame_price.json", digest)
    path = ROOT / "work/geodesic_correspondence/framephase/plan.txt"
    require(
        hashlib.sha256(path.read_bytes()).hexdigest()
        == source["plan"]
        == doc["pins"]["framephase/plan.txt"],
        "frame plan",
    )
    require(
        doc["followup"]["separate_from_plan"]
        and doc["followup"]["rails"] == 10
        and doc["axis_minus_diagonal"] == "r**6/3840",
        "follow-up",
    )
    for L, row, trial in zip((20, 200), doc["panels"], source["rows"], strict=True):
        require(
            row["L"] == trial["L"] == L
            and row["sizes"] == [4, 8, 8]
            and row["weights"] == trial["weights"],
            "orbit inputs",
        )
        require(
            F(row["det"]) == 2 * F(trial["det_half_axis_basis"]) != 0
            and row["K"] == trial["K"],
            "basis",
        )
        target = F(trial["cosines"][0])
        scalar = F(row["floor"])
        require(
            scalar == F(trial["scalar_floor"])
            and max(map(abs, map(F, trial["axis_minus_orbits"])))
            == F(row["actual"])
            >= scalar,
            "scalar bound",
        )
        require(
            0
            < F(trial["ten_rail_floor"])
            == 2 * (4 * (1 - target**2)) ** 4 * scalar / 512
            <= scalar,
            "unitary follow-up",
        )
    doc["pins"]["engine/frame_price.json"] = digest


def verify_bulk(doc, branch):
    from .bulk_price import price

    digest = "bf84693a56429bfbdc580d0e201d74ae0dc3ad3793232aca705b2910b12d0aa4"
    rows = pinned(OUT / "bulk_price.json", digest)
    require(
        doc["pins"]["phasebranch/external.json"]
        == branch["pins"]["phasebranch/external.json"],
        "same intervals",
    )
    require(len(rows) == 6, "bulk cases")
    for d in (2, 3):
        group = [r for r in rows if r["d"] == d]
        for key, trial, case in zip(
            ("one", "five", "relative"), doc["dims"][str(d)], group, strict=True
        ):
            best = case["best"]
            floor = trial["floor"]
            require(
                floor == best["rank_d1_d2_h_sQ_sP"][0]
                and case["max_denominator"] >= trial["first_omitted_denominator"] - 1,
                "bulk floor coverage",
            )
            bounds = {
                (cand["p"], cand["q"]): cand["rank_d1_d2_h_sQ_sP"]
                for cand in case["candidates"]
            }
            require(
                len(bounds) == len(trial["candidates"])
                and tuple(branch["minimum"][key][:2]) in bounds,
                "candidate set",
            )
            for option in trial["candidates"]:
                p, q = option["P"], option["Q"]
                exact = price(p, q, d)["rank_d1_d2_h_sQ_sP"]
                require(
                    list(exact) == bounds[p, q] == option["minimum"]
                    and exact[0] >= floor,
                    "divisor minimum",
                )
                r = option["relaxed"]
                require(
                    d**d * (r - 1) ** (d + 1)
                    < 2 * (d + 1) ** (d + 1) * p**d * q
                    <= d**d * r ** (d + 1),
                    "continuous floor",
                )
    require(
        (rows[0]["best"]["p"], rows[0]["best"]["q"]) == (200772, 971), "second fraction"
    )
    doc["pins"]["engine/bulk_price.json"] = digest


def verify_joint(root, data):
    """Price monotone endpoints independently with a narrower decimal π bracket."""
    src = pinned(
        root / "jointscale/inputs.json", data["pins"]["jointscale/inputs.json"]
    )
    values = src["adjusted_2022"] | src["reported"]

    def endpoint(key, side):
        mid, radius = map(F, values[key])
        return mid + side * radius

    c, h = (F(src["si_exact"][key]) for key in ("c", "h"))
    pi = F("3.141592653589793238462643383279")
    require(data["corners"] == 512, "external comparison coverage")
    for side, idx in ((-1, 0), (1, 1)):

        def verify_end(key, value, low, high, idx=idx, side=side):
            reported = F(data["exact"][key][idx])
            require(
                low < reported < high
                and 0 <= side * (reported - value) <= abs(value) * F("1e-13"),
                key,
            )

        pred = (1 + 1 / endpoint("p_e", side)) / (1 + 1 / endpoint("mu_e", -side))
        observed = endpoint("Mu_Hz", side) / endpoint("H_Hz", -side)
        verify_end("common_res", observed / pred - 1, F("8.55e-8"), F("9.38e-8"))
        angle = pi + idx * F("1e-30")
        a = endpoint("alpha", -side)
        anomaly = endpoint("electron_g_abs_over_2", side) - 1 - a / (2 * angle)
        verify_end("anomaly_gap", anomaly, F("-1.758e-6"), F("-1.757e-6"))
        ratio = (
            2
            * angle
            * endpoint("G_SI", side)
            * endpoint("electron_kg", side) ** 2
            * endpoint("p_e", side)
            / (a * h * c)
        )
        verify_end("gravity_to_electric_ep", ratio, F("4.407e-40"), F("4.409e-40"))


def verify():
    root = ROOT / "work/geodesic_correspondence"
    docs = {k: pinned(root / k / "audit.json", v) for k, v in PINS.items()}
    verify_joint(root, docs["jointscale"])
    impulse = docs["commonimpulse"]
    reset = pinned(
        root / "sameclock/audit.json", impulse["pins"]["sameclock/audit.json"]
    )
    loss = [
        F(6, 5) * sum(pair) / reset["unit"] for pair in zip(*reset["left"], strict=True)
    ]
    require(
        loss == list(map(F, impulse["loss"])) and loss[0] > F("4.41810e-7"),
        "signed transport",
    )
    for (lo, hi), (mass, _) in zip(reset["left"], reset["gram"][:2], strict=True):
        require(0 < lo <= hi < mass * F(".31973333"), "positive class transfer")
    branch = docs["phasebranch"]
    pins = branch["pins"]
    blocks = pinned(OUT / "phase_branch.json", pins["engine/phase_branch.json"])
    require(
        blocks["plan"]
        == pins["phasebranch/plan.txt"]
        == hashlib.sha256((root / "phasebranch/plan.txt").read_bytes()).hexdigest(),
        "band plan",
    )
    require(len(blocks["cases"]) == 16, "folds")
    for row in blocks["cases"]:
        a, b = row["first"], row["second"]
        require(
            a[0] == 2 * row["Q"]
            and b[0] == row["P"]
            and max(a[1], b[1]) < 3e-15
            and 8 * row["Q"] * row["P"] <= (a[0] + b[0]) ** 2,
            "folded pair",
        )
    prices = pinned(OUT / "phase_price.json", pins["engine/phase_price.json"])
    target = pinned(
        root / "phasebranch/external.json", pins["phasebranch/external.json"]
    )
    center = F(target["value"])
    for name, row in zip(("one", "five", "relative"), prices, strict=True):
        p, q, n, _, broad, residual, appendix = branch["minimum"][name]
        radius = F(row["radius"])
        lo, hi = center - radius, center + radius
        require(
            all(ceil(j * lo) > hi * j for j in range(1, q))
            and p == ceil(q * lo) <= q * hi
            and F(p, q) - center == F(residual),
            "least product",
        )
        require(
            p * q == n == row["PQ"]
            and isqrt(8 * n - 1) + 1 == broad == row["simple_rank"],
            "central bound",
        )
        require(appendix == row["rank_floor"] >= broad, "separate appendix")
    verify_frame(docs["framephase"])
    verify_bulk(docs["bulkphase"], branch)
    return docs


def register(add, hashes):
    docs = verify()
    hashes.update(PINS)
    for source, name, rule, prep, obs, claim, _ in claims():
        add(
            source,
            rule,
            prep,
            obs,
            "specified domain",
            claim,
            True,
            {
                "pins": docs[source]["pins"],
                "limit": "External target only. No simultaneous confidence or native identification."
                if source == "jointscale"
                else "Conditional. No empirical carrier assignment, rank sufficiency or calibrated impulse inferred.",
            },
            grade=GRADE,
            fact_id="branch_" + name,
        )


def review(check):
    out = {}
    for _, name, rule, prep, obs, claim, bad in claims():
        out["branch_" + name] = check(rule, claim, prep=prep, obs=obs, grade=GRADE)
        out["wrong_branch_" + name] = check(rule, claim, prep=bad, obs=obs, grade=GRADE)
    return out
