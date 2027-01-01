"""Finite launch and retained supports, graph limits and transient cooperation."""

from fractions import Fraction as F

import numpy as np

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE, RULE
from .random_sink import sinks
from .stock_filter import require
from .subhalf import THEORY, bound

TRANSFER = "5990d6578722cf875f7fa976eefc7e049fbc94403415ad160e8b37cbf95f35bd"
GRAPH = "canonical autonomous unit rate, exactly one ±8 product per row, two distinct parents, self allowed"
ANY = "any finite dependency graph, |x|≤1"
IID = "independent uniform unordered parent pairs per row, graph then frozen"
START = (
    IID
    + ", fixed iid magnitudes independent of graph, u lower positive fixed magnitude"
)
LIMIT = "probability tending to one, conditional analytic"
RANDOM = "100 pinned graph panel, 96 ticks"
LINE = "fixed(0), zero field, writers x_A at ±1 independently moved to ±17, x_B reader at −1, total 5.25ρ²"


def minimum_sets(parent):
    """One smallest launch and one smallest autonomous set under GRAPH."""
    p = np.asarray(parent)
    require(
        p.ndim == 2
        and p.shape[1] == 2
        and len(p) >= 2
        and p.dtype.kind in "iu"
        and p.min() >= 0
        and p.max() < len(p)
        and (p[:, 0] != p[:, 1]).all(),
        "distinct parents",
    )
    cyclic = []
    terminals = sinks(p)
    for terminal in terminals:
        sites = terminal["sites"]
        d = terminal["period"]
        labels = {sites[0]: 0}
        queue = [sites[0]]
        for j in queue:
            for k in p[j].tolist():
                idx = (labels[j] + 1) % d
                if k not in labels:
                    labels[k] = idx
                    queue.append(k)
                require(labels[k] == idx, "cyclic partition")
        cyclic.extend([j for j in sites if labels[j] == i] for i in range(d))
    return min(cyclic, key=len), min((t["sites"] for t in terminals), key=len)


def claims():
    yield (
        "min_launch",
        GRAPH,
        ANY,
        "minimum robust launch count",
        "smallest terminal cyclic class",
        GRADE,
    )
    yield (
        "min_keep",
        GRAPH,
        ANY,
        "minimum robust retained count with complement permanently unavailable",
        "smallest terminal component",
        GRADE,
    )
    yield (
        "primitive_loss",
        GRAPH,
        ANY + ", unique period-one terminal component",
        "zero one terminal site at launch, arbitrary permitted redistribution",
        "eventual full extinction",
        GRADE,
    )
    yield (
        "graph_size",
        GRAPH,
        IID,
        "both minimum counts divided by N",
        "converge in probability to positive α solving 1−α=exp(−2α)",
        LIMIT,
    )
    yield (
        "graph_cold",
        GRAPH,
        START + ", Pr(magnitude<u)>0",
        "eventual state",
        "full extinction",
        LIMIT,
    )
    yield (
        "graph_warm",
        GRAPH,
        START + ", magnitudes ≥u and Pr(magnitude>u)>0",
        "terminal component",
        "enters high box",
        LIMIT,
    )
    yield (
        "graph_equal",
        GRAPH,
        ANY + ", all magnitudes u",
        "magnitude",
        "remains at unstable u",
        GRADE,
    )
    yield (
        "graph_panel",
        GRAPH,
        RANDOM,
        "uniform signed [−1,1]",
        "40 of 100 clear by 96",
        "binary64",
    )
    yield (
        "graph_rise",
        GRAPH,
        "same 100 frozen graphs, fresh iid [.25,.49] magnitudes",
        "all sites above .5",
        "all by tick five",
        "binary64",
    )
    yield (
        "graph_null",
        GRAPH.replace("±8", "±4"),
        RANDOM,
        "all 664 launches",
        "clear by tick eleven",
        "binary64",
    )
    yield (
        "two_emit",
        RULE,
        LINE,
        "h2(0)>0 and B4(+1)/s²>.3600001",
        "iff both writers local",
        "binary64",
    )


def audit():
    root = ROOT / "work/geodesic_correspondence"
    chart = pinned(root / "collective/audit.json", THEORY)
    doc = pinned(root / "cooperation/audit.json", TRANSFER)
    require(doc["pins"]["collective/audit.json"] == THEORY, "collective dependency")

    def read(name):
        return pinned(
            ROOT / "work/geodesic_lab/natural" / name, doc["pins"]["natural/" + name]
        )

    for name in ("stable", "unstable"):
        a, b = map(F, chart["controls"][name])
        require((bound(a, 8) - a) * (bound(b, 8) - b) < 0, "fixed points")
    rows = read("random_sink.json")["rows"]
    sub = read("subhalf.json")["rows"]
    require(len(rows) == len(sub) == 100, "cohort")
    for r, s in zip(rows, sub, strict=True):
        initial, kept = minimum_sets(r["parent"])
        require(
            initial == kept and len(r["sinks"]) == 1 and r["sinks"][0]["period"] == 1,
            "sample sink",
        )
        require(
            (s["n"], s["k"]) == (r["n"], r["k"])
            and s["8"][5][0] > 0.5
            and s["4"][8][2] == 0,
            "paired onset",
        )
    for m, stats in doc["cleared"].items():
        for name, counts in stats.items():
            group = [
                r["trials"][m]["runs"][name]
                for r in rows
                if name in r["trials"][m]["runs"]
            ]
            require(
                [len(group), sum(r["dead"] is not None for r in group)] == counts,
                "graph outcomes",
            )
    require(
        max(t["dead"] for r in rows for t in r["trials"]["4"]["runs"].values()) == 11,
        "null deadline",
    )
    coop = read("cooperative.json")
    require(coop["total"] < 0.00004 and len(coop["rows"]) == 4, "low power")
    for row, ratio in zip(coop["rows"], doc["native"], strict=True):
        both = row["sites"] == [-1, 1]
        require(
            row["ratio"] == ratio and (ratio > 0.3600001) == both == (row["h2"] > 0),
            "relocated writer",
        )
    return doc


def register(add, hashes):
    doc = audit()
    hashes.update(collective=THEORY, cooperation=TRANSFER)
    for name, rule, p, o, k, g in claims():
        finite = g == "binary64"
        span = (
            "through tick 4"
            if rule == RULE
            else ("12 ticks" if name == "graph_rise" else "96 ticks")
        )
        add(
            "cooperation" if finite else "collective",
            rule,
            p,
            o,
            span if finite else ("N→∞" if g == LIMIT else "unbounded ticks"),
            k,
            True,
            {
                "scope": "Conditional on the specified sign, multiplicity, graph and launch laws. Finite observations do not certify asymptotic formation.",
                "receipts": doc["pins"] if finite else {},
            },
            grade=g,
            fact_id=name,
        )


def review(check):
    out = {
        name: check(rule, k, prep=p, obs=o, grade=g)
        for name, rule, p, o, k, g in claims()
    }
    for name, rule, p, o in [
        (
            "min_launch",
            GRAPH,
            "self and repeated parent allowed",
            "minimum robust launch count",
        ),
        ("primitive_loss", GRAPH, ANY + ", period-two sink", "one terminal zero"),
        ("graph_size", GRAPH, "exchangeable rows", "both minimum counts divided by N"),
        ("graph_cold", GRAPH, "finite draw with one value below u", "eventual state"),
        ("graph_warm", GRAPH, START + ", all magnitudes u", "terminal component"),
        ("two_emit", RULE, LINE, "persistent assembly"),
        ("graph_panel", RULE, RANDOM, "uniform signed [−1,1]"),
    ]:
        _, _, _, _, k, g = next(c for c in claims() if c[0] == name)
        out["excluded_" + name] = check(rule, k, prep=p, obs=o, grade=g)
    return out
