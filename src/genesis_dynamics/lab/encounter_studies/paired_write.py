"""Conditional analytical claims for the occupied clock, separate from finite trials."""

from fractions import Fraction as F
from itertools import product

from .fabric_freeze import ROOT, pinned
from .sender import PIN, TWO_PIN, WIDTHS
from .stock_filter import require
from .write_balance import RULE

COUNT = "33945bc208dceaa910e0edb944df74a472bc78ccb59beb80b111051900277bc0"
WRITE = "c6ff3e3899f81a9e825c16b0418d43a3d900fda2a58826ef9f6fadd3d04cb5d1"
BASE = "nominal synchronized negative 23 clock, infinite line, occupied timing only"
SYMBOL = BASE + ", outgoing matched delay symbol after dividing two neutral factors"
SPECTRUM = "directed winding and analytic determinant identity"
CROSS = "analytic nonlinear existence with directed arithmetic"
ROOTS = "exactly two simple growing roots, both real"
EXTRA = "additional complex growing pair"
SWITCH = "there exist u and alternating-sign u' switching continuous registration at D and D+1"
MOVIE = "isolated normalized site-power movie determines continuous registration"
READ = "uninterrupted signed interior or sufficiently wide h aperture at sufficiently small fixed tolerance"


def count_check(doc):
    cells = doc["cells"]
    m, r = doc["den"]
    unit = doc["unit"]
    require(
        len(cells) == 1830
        and doc["size"] == 263
        and (m, r, unit) == (2**49, 2**24, 10**10),
        "winding scales",
    )
    require(
        all(0 <= d < m and 0 <= e < r and l <= h for d, e, l, h in cells), "cell prices"
    )
    low, high = [sum(row[i] for row in cells) for i in (2, 3)]
    # The real closures force a half-circle increment in integer multiples of pi.
    require(
        [low, high] == doc["phase"]
        and 4 * unit < low < high < 9 * unit
        and doc["winding"] == 2,
        "half winding",
    )
    return {
        "cells": len(cells),
        "half_phase": [str(F(v, unit)) for v in (low, high)],
        "max_defects": [
            str(F(max(row[i] for row in cells), den)) for i, den in enumerate((m, r))
        ],
    }


def crossing_check(doc, fast, slow):
    require(
        doc["pins"] == {"rootcount": COUNT, "sender": PIN, "tworates": TWO_PIN},
        "write dependencies",
    )
    t = F(doc["strength"])
    m = F(998, 1000)
    require(
        t == F(4, 5)
        and F(56, 100) < t * m * m
        and t < m * m
        and doc["widths"] == [width + 1 for _, width in WIDTHS],
        "uniform comparison",
    )
    lo, hi = [F(row["beta"]) for row in slow["roots"]]
    a, b = map(F, fast["bracket"])
    # Reciprocal pole order z_fast < sqrt(z_fast) < z_slow < sqrt(z_slow).
    require(1 < lo < hi and hi**2 < a < b, "pole-free saddle circles")
    q = fast["form"]
    margins = []
    for i in range(2):
        for scale, box in (
            (fast["scale"], (q[i][i], q[i + 2][i + 2], q[i][i + 2])),
            (slow["scale"], slow["test"][i]),
        ):
            corners = list(product(*box))
            require(
                len({(a > d, k > 0) for a, d, k in corners}) == 1, "fixed orientation"
            )
            ratio = max(abs(F(a + d, 2 * k)) for a, d, k in corners)
            delta = min(abs(a - d) for a, d, k in corners)
            mixed = min(abs(k) for a, d, k in corners)
            det = F(4 * delta * mixed, scale**2) * (1 - ratio**2)
            require(ratio < F(1, 10) and det > F(29, 10000), "transverse leading zero")
            margins.append({"max_ratio": str(ratio), "det_per_b2": str(det)})
    require(doc["jacobian"] == margins, "both arms and rates")


TAIL = "369ab49247cb015ce0c2bf4521bf688e2e1e25e73e2a7f2f727fff1fb01e9c44"
TAIL_PREP = BASE + (
    ", either common wing, eight consecutive slots, phase zero, sufficiently large D, "
    "t=(4/5)^D, tuned coefficients along one direction perpendicular to nominal at 25+D+1, "
    "nominal references and field, no subsequent edits"
)
FIELD_TEST = "continuous h, sufficiently wide fixed receiver aperture and sufficiently small fixed tolerance"
TAIL_SWITCH = "some matched pair at each distance gives a fixed positive field distinction after initial aperture agreement"
COARSE = "initial combined per-site powers, background, four class totals and entire aligned isolated power movie determine uninterrupted registration"


def tail_check(doc, angular):
    require(
        doc["pins"] == [angular, WRITE]
        and doc["width"] == 8
        and doc["parities"] == 2
        and doc["shape"] == "one common real direction"
        and doc["zeros"] == ["g", "-m_fast^2", "-m_slow^2"]
        and list(map(F, doc["stock_added"])) == [F(1, 2)] * 2,
        "tail match preparation",
    )
    # Within each distance the sign difference may touch only the tangent parity.
    signs = {"u": [1] * 8, "odd reversed": [1, -1] * 4, "-u": [-1] * 8}
    require(
        [row[0] for row in doc["signs"]] == ["u", "odd reversed"], "registered diagonal"
    )
    for shift, (success, control) in enumerate(doc["signs"]):
        changed = [j for j in range(8) if signs[success][j] != signs[control][j]]
        require(changed == list(range(1 - shift, 8, 2)), "same absolute tangent parity")


def cases():
    yield "tailmatch_field", TAIL_SWITCH, TAIL_PREP, FIELD_TEST, CROSS, True
    yield "tailmatch_coarse", COARSE, TAIL_PREP, FIELD_TEST, CROSS, False
    yield "rootcount", ROOTS, SYMBOL, "open delay disk", SPECTRUM, True
    yield "rootcount_extra", EXTRA, SYMBOL, "open delay disk", SPECTRUM, False
    for kind, width in WIDTHS:
        prep = (
            BASE + f", phase zero, either common arm, quiet {kind} width {width + 1}, "
            "consecutive slots, sufficiently large D, t=(4/5)^D, distance-adjusted u, "
            "u'[j]=(-1)^j u[j], nominal scalars, no subsequent edits"
        )
        yield "pairedwrite_" + kind, SWITCH, prep, READ, CROSS, True
        yield "pairedwrite_movie_" + kind, MOVIE, prep, READ, CROSS, False


def register(add, hashes):
    base = ROOT / "work/geodesic_correspondence"
    count = count_check(pinned(base / "rootcount/audit.json", COUNT))
    doc = pinned(base / "pairedwrite/audit.json", WRITE)
    crossing_check(
        doc,
        pinned(base / "sender/audit.json", PIN),
        pinned(base / "tworates/audit.json", TWO_PIN),
    )
    hashes.update(rootcount=COUNT, pairedwrite=WRITE)
    tail = pinned(base / "tailmatch/audit.json", TAIL)
    tail_check(tail, hashes["angularwrite"])
    hashes["tailmatch"] = TAIL
    for name, key, prep, obs, grade, value in cases():
        if grade == SPECTRUM:
            source = "rootcount"
            time = "eight-tick restored derivative"
            data = dict(
                count,
                fast=PIN,
                slow=TWO_PIN,
                scope="Outgoing occupied problem only. Two neutral coordinates retained in settlement.",
            )
        elif name.startswith("tailmatch_"):
            source = "tailmatch"
            time = "one settles per pair, control departs by ceil(.417 (D+1)+311 ln(1/t)) eight-tick blocks"
            data = dict(
                tail,
                order=["settles", "departs"],
                control=hashes["senderpower"],
                scope="Combined initial site powers match within each distance. All four trials add t²/2 to each occupied class and zero to both dark classes. No signed equality, minimal width, explicit launch or lasting record.",
            )
        else:
            source = "pairedwrite"
            time = "success for all time, other trials depart by ceil(.417 (D+1)+311 ln(1/t)) eight-tick blocks"
            data = dict(
                doc,
                causal=hashes["causalrank"],
                control=hashes["senderpower"],
                outcomes={"D": ["settles", "departs"], "D+1": ["departs", "settles"]},
                scope="Order u,u'. Equal isolated power movies. Combined initial powers may differ. No explicit D, numerical launch, autonomous preparation, distinct final pins or lasting record.",
            )
        add(source, RULE, prep, obs, time, key, value, data, grade=grade, fact_id=name)


def review(check):
    rows = {
        name: check(RULE, key, prep=prep, obs=obs, grade=grade)
        for name, key, prep, obs, grade, _ in cases()
    }
    for label, key, obs, grade in (
        ("across", "combined site powers match across distances", FIELD_TEST, CROSS),
        ("minimum", "eight slots necessary", FIELD_TEST, CROSS),
        ("permanent", TAIL_SWITCH, "late record", CROSS),
        ("native", TAIL_SWITCH, FIELD_TEST, "binary64"),
    ):
        rows["tailmatch_" + label] = check(
            RULE, key, prep=TAIL_PREP, obs=obs, grade=grade
        )
    rows["rootcount_ring"] = check(
        RULE, ROOTS, prep="finite periodic ring", grade=SPECTRUM
    )
    rows["rootcount_dark"] = check(RULE, ROOTS, prep="unused timing", grade=SPECTRUM)
    for label, key, prep, obs, grade in (
        ("native", SWITCH, "explicit finite D", READ, "binary64"),
        ("automatic", SWITCH, "autonomously selected sender", READ, CROSS),
        ("record", "late reader distinguishes the sign", "*", "late read", CROSS),
        ("pins", "distinct settled coordinates", "*", READ, CROSS),
        ("leading", SWITCH, "limiting quadratic cancellations only", READ, CROSS),
    ):
        rows["pairedwrite_" + label] = check(RULE, key, prep=prep, obs=obs, grade=grade)
    return rows
