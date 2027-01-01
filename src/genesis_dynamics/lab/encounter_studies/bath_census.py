"""Check frozen finite mixed-bath events and limiting-law misses without rerunning the scan."""

from collections import Counter
from fractions import Fraction as F

from .fabric_freeze import pinned
from .stock_filter import require

PLAN = "b6c8c2c8154188283a5ac2a8b60e2af8199cfe5017fd4551eccbfba37f24ab12"
PRED = "9d78cc8c652bd5372885a968c83715be6525addcd6e11052c5c791b8ad370e23"
RAW = "d47aa16825c9a7fb75ceb2b48d2dd8d9f7384faf7149e3aed573e3d3addce217"
SCORE = "beec9376ce7ddc4333249f481952e2e1db99916e7c014f2a3d2b356d3b9f1888"
GRADE = "finite deterministic mixed-bath census, native CSR candidate replay"
PREP = "onebath phase zero, centers 64m for 0≤m<2²⁰, x(−1)=1 and y(+1)=±1 in ερ units, ε=1/40 and 1/80"
OBS = "every strict flash triple (m,t,j), |j|≤6"
CUT = "turn-disabled control leaves event triples unchanged"
MISS = "80+ target at t5 j=1 within 25% of extrapolated count"


def check_row(n, s, run, pred, score):
    require(
        (run["epsilon"], run["sign"]) == (1 / n, s)
        and (pred["n"], pred["s"]) == (n, s) == (score["n"], score["s"]),
        "case order",
    )
    triples = [[m, t, j] for m, events in run["events"] for t, j, h in events if h > 0]
    require(
        triples == run["triples"] == sorted(pred["hits"]) and score["exact"],
        "forecast triples",
    )
    require(
        not any(score["cut"].values()) and not any(score["mismatch"].values()),
        "disabled turn or forecast mismatch",
    )
    by_trial = Counter(m for m, t, j in triples)
    require(
        max(by_trial.values()) == 2 and set(by_trial) <= set(run["checked_ids"]),
        "replayed double hits",
    )
    doubles = Counter(
        str([(t, j) for t, j, h in events])
        for _, events in run["events"]
        if len(events) > 1
    )
    require(
        doubles == score["pairs"] and all("(3, 0)" in pair for pair in doubles),
        "recurring pairs",
    )
    null = 2**20 - len(by_trial)
    require(
        null == run["null"] == pred["empty"] == score["null"]
        and sum(doubles.values())
        == run["multiple"]
        == pred["multiple"]
        == score["multiple"],
        "multiplicity and empty trials",
    )
    counts = Counter((t, j) for m, t, j in triples)
    require(
        [[counts[t, j] for j in range(-6, 7)] for t in range(1, 6)] == run["counts"],
        "all positions",
    )
    actual = [len(triples), counts[5, 1]]
    base = F("0.23179193286994") * 2**20 / n**2
    expected = [6 * base, base * F((3 - 4 * s) ** 2, 25)]
    verdict = [
        abs(x - e) <= e * tol
        for x, e, tol in zip(actual, expected, (F(15, 100), F(25, 100)), strict=True)
    ]
    require(
        actual == score["actual"] == [pred["events"], pred["target"]]
        and expected == list(map(F, pred["expectation"]))
        and verdict == pred["passes"] == score["passes"] == [True, (n, s) != (80, 1)],
        "retain unrounded extrapolation miss",
    )
    require(
        run["closest_skip"][0] < -1e-8
        and run["max_pre_first_err"] < 1e-8
        and not run["disagreements"],
        "prefilter guard",
    )
    return {
        "n": n,
        "sign": s,
        "actual": actual,
        "expectation": list(map(str, expected)),
        "passes": verdict,
        "counts": run["counts"],
        "null": null,
        "doubles": dict(doubles),
        "cut": score["cut"],
        "min_margin": run["closest"][0],
        "peak_h": run["peak_h"],
    }


def load(root, local, hashes):
    raw = pinned(local / "bath_scan.json", RAW)
    pred = pinned(root / "phasepanel/audit.json", PRED)
    scores = pinned(local / "bath_score.json", SCORE)
    require(
        pred["plan"] == PLAN
        and scores["raw"] == RAW
        and scores["pred"] == PRED
        and raw["N"] == pred["trials"] == 2**20
        and (raw["phase0"], raw["stride"], raw["margin"]) == (0, 64, 1e-8),
        "panel pins",
    )
    rows = [
        check_row(n, s, r, p, g)
        for (n, s), r, p, g in zip(
            ((40, 1), (40, -1), (80, 1), (80, -1)),
            raw["runs"],
            pred["rows"],
            scores["comparison"],
            strict=True,
        )
    ]
    require(
        sum(r["actual"][0] for r in rows) == 2392
        and sum(sum(r["doubles"].values()) for r in rows) == 146,
        "aggregate",
    )
    hashes.update(phasepanel=PRED, bath_scan=RAW, bath_score=SCORE)
    return {"rows": rows, "plan": PLAN, "raw": RAW, "score": SCORE}


def cases():
    yield "census_exact", "2392 predicted triples match", PREP, OBS, GRADE, True
    yield "census_double", "146 double hits all include t3 j0", PREP, OBS, GRADE, True
    yield "census_cut", CUT, PREP, OBS, GRADE, True
    yield "census_miss", MISS, PREP, OBS, GRADE, False


def controls():
    yield "census_wide", CUT, "fixed-stock 33-coefficient launch", OBS, GRADE
    yield "census_amplitude", CUT, PREP, "equal field amplitudes", GRADE
    yield "census_late", CUT, PREP, "arbitrary horizon", GRADE
