"""Separate the limiting two-bin law from the retrospective central-hit comparison."""

from fractions import Fraction as F
from math import fsum, sqrt

from . import bath_census as census
from .fabric_freeze import pinned
from .stock_filter import require

PIN = "f23ee23d0d20f523d93b91162e0e1572209c379ccb64573269e4ae744e6b38a7"
READ = "8a119e182505e8019ee72d1f95b7661fa3656748635d673bfabe32c60af0c417"
LIMIT = "onebath, fixed arms l,r at x(−1),y(+1), narrow or fixedcount correction, disjoint guarded trials"
BINS = "strict h3(0) hits, B3(0)/ρ² above and below .296"
SPLIT = "leading counts divided by C ε² are (3l+r)²/10 and (l−3r)²/10"
SIGN = "above predicts negative B5(+1) change and below positive versus disabled turn"
GRADE = "spatial limit before ε↓0, exact readings"
HITS = census.PREP + ", all retained h3(0) centers including doubles"
FINITE = "retrospective finite native, gated sums divided by 2²⁰ ρ² τ ε³"
POWER = "B5(+1) power versus global and tick-3-only turn controls"
RESULT = "816 signs agree across both cuts, signed means depend on cut for ε=1/40"


def split_check(doc, bath, pin, fix):
    unit = doc["unit"]
    require(
        unit == bath["unit"] == 10**15
        and doc["pins"] == {"onebath": pin, "fixedcount": fix},
        "split dependencies",
    )
    products = []
    for peak, post in zip(doc["peaks"], bath["post"], strict=True):
        x, y = [F(sum(b), 2 * unit) for b in post]
        p = x * y
        b = x * x + y * y
        require(
            peak["product"][0] <= unit * p <= peak["product"][1]
            and peak["central"][0] <= unit * b <= peak["central"][1],
            "post-peak read",
        )
        sign = peak["pair"]
        require(
            max(k * sign for k in peak["product"]) < 0
            and min((k - F(296, 1000) * unit) * sign for k in peak["central"]) > 0,
            "bin direction",
        )
        products.append(p)
    C = F(sum(bath["count"]), 2 * unit)
    cases = {}
    for row in doc["cases"]:
        l, r = row["arms"]
        a, b = 3 * l + r, l - 3 * r
        require(
            row["tenths"] == [a * a, b * b] and a * a + b * b == 10 * (l * l + r * r),
            "orthogonal count sum",
        )
        num = C * 8 * (products[0] * abs(a) ** 3 + products[1] * abs(b) ** 3) / 30
        for factor, key in [(1, "right_difference"), (2, "moment")]:
            lo, hi = row[key]
            # Compare the irrational middle value by signed squaring.
            v = num * factor * unit
            require(
                lo * abs(lo) * 10 <= v * abs(v) <= hi * abs(hi) * 10,
                "signed coefficient",
            )
        cases[l, r] = row
    arms = [cases[1, 0]["tenths"], cases[0, 1]["tenths"]]
    both = [cases[1, 1]["tenths"], cases[1, -1]["tenths"]]
    require(
        sum(arms[0]) == sum(arms[1]) == 10
        and sum(both[0]) == sum(both[1]) == 20
        and sum(abs(a - b) for a, b in zip(*arms, strict=True)) == 16
        and all(F(abs(a - b), a + b) == F(3, 5) for a, b in zip(*both, strict=True)),
        "D and visibility",
    )
    return {s: cases[1, s]["right_difference"] for s in (1, -1)}


def review_read(read, raw, limits):
    require(
        read["pin"] == census.RAW and read["N"] == raw["N"] == 2**20, "central subset"
    )
    reports = []
    for group, run in zip(read["runs"], raw["runs"], strict=True):
        g, rows = group["report"], group["rows"]
        require(
            [[r["m"], r["events"]] for r in rows]
            == [
                [m, events]
                for m, events in run["events"]
                if any((t, j) == (3, 0) for t, j, _ in events)
            ],
            "retain doubles",
        )
        eps, s = run["epsilon"], run["sign"]
        require(
            (g["eps"], g["s"], g["count"]) == (eps, s, len(rows)),
            "retrospective grouping",
        )
        scale = read["N"] * 2**-20 * eps**3
        for key, cut, obs in (
            ("delta", "off", "full"),
            ("local", "h3_off", "isolated"),
        ):
            stats = g[obs]
            require(
                all(r[key] == r["p"] - r[cut] and r[key] * r["pred"] > 0 for r in rows),
                "native response sign",
            )
            require(
                abs(fsum(r[key] for r in rows) / scale - stats["scaled"]) < 1e-13,
                "all-center normalization",
            )
            for sig in (-1, 1):
                subset = [r for r in rows if r[key] * sig > 0]
                require(len(subset) == stats["bins"][str(sig)]["count"], "sign counts")
        require(
            (g["full"]["scaled"] != g["isolated"]["scaled"]) == (eps == 0.025),
            "prior flashes",
        )
        rounded = (8 * 0.23179193286994 / 3) * (
            -0.331626 * 0.454681 * abs((3 + s) / sqrt(10)) ** 3
            + 0.440081 * 0.287825 * abs((1 - 3 * s) / sqrt(10)) ** 3
        )
        require(
            abs(rounded - g["full"]["limit"]) < 1e-14
            and abs(rounded - sum(limits[s]) / 2e15) > 1e-8,
            "retain rounded prediction",
        )
        reports.append(dict(g, certified_interval=limits[s], unit=10**15))
    require(sum(g["count"] for g in reports) == 816, "central sample")
    return {"reports": reports, "pin": READ, "raw": census.RAW}


def load(root, local, hashes, bath, pin, fix):
    doc = pinned(root / "splitcount/audit.json", PIN)
    limits = split_check(doc, bath, pin, fix)
    actual = review_read(
        pinned(local / "bath_read.json", READ),
        pinned(local / "bath_scan.json", census.RAW),
        limits,
    )
    hashes.update(splitcount=PIN, bath_read=READ)
    return doc, actual


def cases():
    yield "split_bins", SPLIT, LIMIT, BINS, GRADE, True
    yield "split_sign", SIGN, LIMIT, BINS, GRADE, True
    yield (
        "split_dv",
        "equal single-arm totals, D=.8, sign visibility .6 per bin and zero pooled",
        LIMIT,
        BINS,
        GRADE,
        True,
    )
    yield (
        "split_means",
        "limiting signed means for ± are approximately −.168819243818 and +.134877092946",
        LIMIT,
        "h3 gated right change divided by ρ² τ ε³",
        GRADE,
        True,
    )
    yield "split_native", RESULT, HITS, POWER, FINITE, True


def controls():
    yield "split_precision", SIGN, LIMIT, BINS, "finite precision guarantee"
    yield "split_numeric", SIGN, HITS, BINS, FINITE
    yield "split_all", RESULT, HITS, "ungated mean over all histories", FINITE
    yield "split_path", "individual path identified", LIMIT, BINS, GRADE
