"""Read-only candidate evaluation outside evolution. JSON query or built-in review."""

import argparse
import hashlib
import itertools
import json
from dataclasses import asdict, dataclass

from ..runtime import require
from .audit import write
from .screen import OUT


@dataclass(frozen=True)
class Scope:
    rule: str
    preparation: str
    observable: str
    horizon: str
    grade: str


def evaluate(scope, claims, facts):
    if not claims:
        raise ValueError("empty predictions")
    conflicts = []
    matches = []
    missing = []
    outside = []
    for key, value in claims.items():
        applicable = []
        for f in facts:
            if f["key"] != key:
                continue
            if not all(
                v == "*" or v == f["scope"][k] for k, v in asdict(scope).items()
            ):
                outside.append(f["id"])
                continue
            applicable.append(f)
            (matches if value == f["value"] else conflicts).append(f["id"])
        if not applicable:
            missing.append(key)
    status = "conflict" if conflicts else "missing" if missing else "survives"
    return {
        "status": status,
        "conflicts": conflicts,
        "matched": matches,
        "missing": missing,
        "outside": outside,
    }


def finite_class(members, property_ids):
    """Necessity only relative to a supplied exhaustive finite list, never inferred globally."""
    if not members or not property_ids <= members.keys():
        raise ValueError("class")
    live = [k for k, r in members.items() if r["status"] == "survives"]
    unknown = [k for k, r in members.items() if r["status"] == "missing"]
    return {
        "survive": live,
        "unknown": unknown,
        "necessary": bool(live)
        and all(
            members[k]["status"] == "conflict" for k in members.keys() - property_ids
        ),
    }


def select(tests):
    """Pick the largest observed pilot spread, retaining a low-response control."""
    if not tests:
        raise ValueError("no applicable pilots")
    return [
        [r[0], r[1]]
        for r in (max(tests, key=lambda r: r[2][0]), min(tests, key=lambda r: r[2][0]))
    ]


def inventory():
    ledger_snapshot = None
    facts = []
    hashes = {}
    missing = []

    def read(name):
        file = OUT / (name + ".json")
        if not file.exists():
            missing.append(name)
            return None
        buf = file.read_bytes()
        hashes[name] = hashlib.sha256(buf).hexdigest()
        return json.loads(buf)

    def add(
        name,
        rule,
        prep,
        obs,
        time,
        key,
        value,
        detail,
        grade="binary64",
        *,
        fact_id=None,
    ):
        facts.append(
            {
                "id": (fact_id or name) + "/" + key,
                "scope": asdict(Scope(rule, prep, obs, time, grade)),
                "key": key,
                "value": value,
                "witness": detail,
                "sha256": hashes[name],
            }
        )

    r = read("mutual")
    if r:
        require(
            r["high"][-1] == [-1, 0, 7, 8] and r["release_error"][-1] < 1e-12, "shift"
        )
        add(
            "mutual",
            "103992",
            "opposite gap6",
            "released profile",
            "1000 after cut",
            "displacement requires continued drift",
            False,
            r["release_error"][-1],
        )
    r = read("middle")
    if r:
        require(len(r["checks"]) == 20 and all(q[3] for q in r["checks"]), "family")
        dead = [q for q in r["checks"] if q[-1] is not None and q[4] == q[5]]
        if dead:
            add(
                "middle",
                "3210",
                "phase gap sign grid",
                "two survivors",
                "300",
                "every pair escapes",
                False,
                dead,
            )
        if r["logs"]["matched"]["dead"] is None and r["logs"]["transfer"]["dead"] == 55:
            add(
                "middle",
                "3210",
                "central transfer",
                "survival",
                "200",
                "power determines response",
                False,
                [55, None],
            )
    r = read("overtake")
    if r:
        from .overtake import rank

        require(
            rank(r["rows"]) == 11 and r["odd_rank"] == 12 and len(r["labels"]) == 12,
            "ranks",
        )
        add(
            "overtake",
            "44176",
            "20 surviving reactions",
            "odd cycle sum",
            "reaction equations",
            "nonzero odd conserved sum",
            False,
            r["labels"],
            "rational rank on supplied reactions",
        )
    r = read("predict")
    if r:
        if r["bias"][0] > 0 > r["bias"][1]:
            add(
                "predict",
                "row19",
                "biased launch",
                "drift sign",
                "800",
                "seed fixes direction",
                False,
                r["bias"],
            )
        require(len(r["rows"]) == 42, "comparison grid")
        rows = r["rows"]
        for g in rows[0]["errors"]:
            worst = max(rows, key=lambda q: q["errors"][g]["residual"])
            add(
                "predict",
                "bare19424",
                "second grid",
                "80-step sup error <= 1e-9",
                "80",
                g,
                worst["errors"][g]["residual"] <= 1e-9,
                {
                    "k": worst["k"],
                    "index": worst["index"],
                    "error": worst["errors"][g]["residual"],
                },
            )
        add(
            "predict",
            "bare19424",
            "second grid",
            "exact sign histories",
            "80",
            "mask",
            all(q["errors"]["mask"]["support"] for q in rows),
            len(rows),
        )
        add(
            "predict",
            "bare19424",
            "second grid",
            "80-step sup error <= 1e-9",
            "80",
            "free continuation",
            max(q["free_error"] for q in rows) <= 1e-9,
            min(q["free_error"] for q in rows),
        )
    r = read("second")
    if r:
        for s in r["tests"]:
            if s["k"] != 133:
                continue
            sample = s["samples"][:4]
            require(
                max(sample) - min(sample) > 2e-9
                and any(set(range(4)) <= set(ids) for ids, t in s["split"]["9"]),
                "separation",
            )
            add(
                "second",
                "bare19424",
                "133 gap3",
                "9-place entry to 1e-9 absolute",
                "28",
                "any deterministic decoder can meet tolerance",
                False,
                {
                    "samples": sample,
                    "diameter": max(sample) - min(sample),
                    "coordinate": s["peak"][:3],
                },
            )
    phase = read("phasecheck")
    if phase:
        pair = {r["k"]: r for r in phase if r["full"]}
        require(
            set(pair) == {17, 238}
            and pair[17]["start"] == pair[238]["start"] == 202
            and pair[17]["result"][0][:2] == ["live", 78]
            and pair[238]["result"][0] == ["zero", 11],
            "phase pair",
        )
        add(
            "phasecheck",
            "bare19424",
            "stationary 17/238",
            "survival",
            "230",
            "position and six shifts suffice",
            False,
            pair,
        )
    record = read("record")
    if record:
        rows = record["logs"]
        require(
            len(rows) == 8
            and {(r["j"], r["a"], r["b"]) for r in rows}
            == {
                (j, a, b) for j in range(2) for a in (0.88, 0.881) for b in (0.8, 0.801)
            },
            "writer grid",
        )
        for r in rows:
            bit = (r["a"] == 0.881, r["b"] == 0.801)[r["j"]]
            require(
                r["pulse"] == bit
                and r["occupied"] != bit
                and [(v["T"], v["escaped"]) for v in r["reads"]]
                == [(501, bit), (521, bit)],
                "record readout",
            )
        add(
            "record",
            "bare19424",
            "early calibrated 38/140/17",
            "occupancy at 455",
            "500",
            "formation amplitudes cannot affect storage",
            False,
            rows,
        )
        add(
            "record",
            "bare19424",
            "early calibrated 38/140/17",
            "reader escape",
            "501 or 521 plus 41",
            "formation amplitudes cannot affect readout",
            False,
            rows,
        )
    sweep = read("record_checks")
    if sweep:
        for j, target in enumerate(([0, 0, 1, 1], [0, 1, 0, 1])):
            curve = {
                r["delta"]: r["bits"]
                for r in sweep
                if r["j"] == j and r["mask"] == 17 and not r["omit"] and not r["shift"]
            }
            require(
                all(
                    curve[d] == target
                    for d in (0, 1e-7, -1e-7, 1e-6, -1e-6, 1e-5, -1e-5)
                )
                and curve[-1e-4] == [1] * 4
                and curve[1e-4] == [0] * 4,
                "calibration",
            )
        add(
            "record_checks",
            "bare19424",
            "early writer offsets",
            "78 at t+2",
            "100..120",
            "selection survives both 1e-4 offsets",
            False,
            [r for r in sweep if abs(r["delta"]) == 1e-4],
        )
    agreement = read("agreement")
    if agreement:
        rows = agreement["logs"]
        require(
            len(rows) == 48
            and {(r["mask"], r["receivers"], r["reads"]) for r in rows}
            == {(k, p, q) for k in (140, 115, 156) for p in range(4) for q in range(4)},
            "agreement grid",
        )
        histories = {}
        for r in rows:
            for i, s in enumerate(r["sides"]):
                present = bool(r["receivers"] >> i & 1)
                query = bool(r["reads"] >> i & 1)
                key = (r["mask"], i, present, query)
                require(
                    histories.setdefault(key, s["history"]) == s["history"],
                    "remote dependency",
                )
                require(
                    s["occupied500"] == (present and r["mask"] != 140)
                    and s["escape"] == (query and (present == (r["mask"] == 140))),
                    "storage polarity",
                )
        both = [r for r in rows if r["receivers"] == 3 and r["reads"] == 3]
        add(
            "agreement",
            "bare19424",
            "38 with 140/115/156 and two stores",
            "dual occupancy",
            "500",
            "isolated mean drift determines both records",
            False,
            {"paths": agreement["paths"], "outcomes": both},
        )
        add(
            "agreement",
            "bare19424",
            "crossed receiver and reader deletions",
            "half histories",
            "0..700",
            "other receiver or reader changes local history",
            False,
            both,
        )
    compat = read("compatibility")
    if compat:
        rows = compat["rows"]
        selected = [r for r in rows if len(r["flips"]) <= 1]
        false = [
            r
            for r in rows
            if r["g7"][3] == r["g7"][7] != str(r["p"])
            and r["comparison"] == r["output"] == 1
        ]
        require(
            len(selected) == 10
            and len(false) == 2
            and all(
                r["comparison"] == r["output"] == (r["g7"][3] == r["g7"][7])
                and r["cuts"] == [1 - r["output"], r["output"], 1 - r["output"]]
                for r in selected
            ),
            "compatibility",
        )
        add(
            "compatibility",
            "fabric",
            "selected ten",
            "comparison",
            "g9",
            "comparison equals M=E",
            True,
            selected,
        )
        add(
            "compatibility",
            "fabric",
            "two triple flips",
            "past",
            "g12",
            "agreement guarantees true past",
            False,
            false,
        )
        mismatch = [v for v in compat["outside"] if (v[2] == v[3]) != v[4]]
        lost = [v for v in compat["outside"] if v[4] != v[5]]
        require(
            (len(compat["outside"]), len(mismatch), len(lost)) == (88, 23, 30),
            "outside",
        )
        add(
            "compatibility",
            "fabric",
            "other single flips",
            "comparison",
            "g9",
            "comparison equals M=E",
            False,
            mismatch,
        )
        add(
            "compatibility",
            "fabric",
            "other single flips",
            "origin",
            "g12",
            "output always copies comparison",
            False,
            lost,
        )
    cons = read("consequence")
    if cons:
        rows = cons["rows"]
        base = [r for r in rows if not r["q"]]
        require(
            len(rows) == 8
            and len(base) == 4
            and all(r["g10"][6:15] == "110100010" for r in rows),
            "center",
        )
        require(
            all(
                r["inputs"][0] == r["inputs"][1]
                and r["first"] != r["second"]
                and r["out"] == r["z"]
                for r in base
            ),
            "repeated inputs",
        )
        add(
            "consequence",
            "fabric",
            "selected P Z",
            "evaluation table",
            "g0 and g13",
            "same inputs force same table",
            False,
            base,
        )
        add(
            "consequence",
            "fabric",
            "selected P Z",
            "origin",
            "g15",
            "output equals Z",
            True,
            base,
        )
        counter = [r for r in rows if r["q"] and r["out"] != r["z"]]
        require(len(counter) == 2, "query contrast")
        add(
            "consequence",
            "fabric",
            "plus19",
            "origin",
            "g15",
            "output equals Z",
            False,
            counter,
        )
    ref = read("access_reference")
    if ref:
        require(ref["pulse"][2][1]["7"] == 28 and ref["pulse"][2][2] == 48, "pulse")
        add(
            "access_reference",
            "3210",
            "vacuum X3 .8",
            "X3 first arrival",
            "through extinction",
            "first arrival follows four ticks per site",
            True,
            ref["pulse"][2],
        )
        mode = ref["modes"][6]
        require(mode[:2] == [0.6, 0.8] and mode[4] - mode[5] > 0.06, "weak phase")
        add(
            "access_reference",
            "weak linear walk",
            "a=.6 q=.8",
            "mode",
            "single frequency",
            "phase and transport factors coincide",
            False,
            mode,
        )
    access = read("access")
    if access:
        for name in ("cold", "formed"):
            r = access[name]
            require(r["decoder"] > 0.15 and r["first"]["1024"] == 1023, "fast branch")
        add(
            "access",
            "3210",
            "111 cold and formed",
            "X3 first arrival",
            "1024",
            "first arrival follows four ticks per site",
            False,
            access["formed"]["first"],
        )
        add(
            "access",
            "3210",
            "111 cold and formed",
            "X3 fixed threshold",
            "16..1024",
            "sustained unit ray",
            True,
            [access[k]["decoder"] for k in ("cold", "formed")],
        )
    grid = read("access_grid")
    if grid:
        pairs = grid["pairs"]
        require(len(pairs) == 128 and len(grid["panels"]) == 64, "coverage")
        hits = [r["mask"] for r in pairs if r["ray_min"] > 0.5]
        require(hits == [103, 113, 134, 144], "two-site contrast")
        add(
            "access_grid",
            "3210",
            "128 two-site X3 pairs",
            "absolute X3 contrast above .5",
            "16..128",
            "all launches send on unit ray",
            False,
            {"hits": hits, "miss": pairs[0]},
        )
        panels = grid["panels"]
        require(
            [r["mask"] for r in pairs if r["decoder"] > 0] == [103, 113]
            and all(r["ray_min"] <= 0.5 for r in panels),
            "decoder scope",
        )
        far = [r for r in panels if r["ends"][-1][-1] > 80]
        require(
            len(far) == 10 and all(r["ends"][-1][0] == 320 for r in far), "dense panel"
        )
        add(
            "access_grid",
            "3210",
            "64 dense backgrounds",
            "any channel contrast above .5",
            "320",
            "pulse cone contains all differences",
            False,
            [(r["kind"], r["seed"], r["ends"][-1]) for r in far],
        )
    ports = read("access_ports")
    if ports:
        require(abs(ports["radius"][0] - ports["radius"][1]) > 0.2, "radius")
        add(
            "access_ports",
            "3210",
            "dense +.88 X1 flip",
            "X3 at +2",
            "1",
            "one site bounds all influence",
            False,
            ports["radius"],
        )
        failures = [r for r in ports["rows"] if r["margin"] <= 0]
        require(
            len(failures) == 32 and all(r["kind"] == "random" for r in failures),
            "port panel",
        )
        add(
            "access_ports",
            "3210",
            "uniform random two-site",
            "X3 fixed threshold",
            "16..128",
            "sustained unit ray",
            False,
            failures[0],
        )
    budgets = read("geometry_scope")
    if budgets:
        for mode, n in (("triad", 23), ("source", 65)):
            cases = {r["n"]: r for r in budgets if r["mode"] == mode}
            require(
                cases[n]["width"] == 64
                and cases[n]["canonical"]
                and not cases[n + 1]["canonical"],
                "degree boundary",
            )
            add(
                "geometry_scope",
                mode,
                "complete wiring",
                "native 64 cap",
                str(n + 1),
                "zero inputs exempt wired terms",
                False,
                cases[n + 1],
                grade="compiled incidence",
            )
    priors = read("contact_priors")
    if priors:
        large = {r["kind"]: r for r in priors if r["n"] == 4096}
        require(
            len(priors) == 20 and all(len(r["samples"]) == 16 for r in priors),
            "prior panel",
        )
        add(
            "contact_priors",
            "row1",
            "independent sources",
            "directed reach",
            "N4096",
            "weak component gives forward reach",
            False,
            large["row1"]["medians"],
            grade="finite graph",
        )
        add(
            "contact_priors",
            "match2",
            "two perfect matchings",
            "fixed receiver zero",
            "N4096",
            "exchangeable draw preserves every permutation",
            False,
            large["match2"]["samples"][0],
            grade="finite graph",
        )
    competition = read("sparse_competition")
    if competition:
        require(
            len(competition) == 48
            and all(
                r["snaps"][-1][0] == 512 and r["snaps"][-1][4] < r["n"] // 2
                for r in competition
            ),
            "competition",
        )
        add(
            "sparse_competition",
            "sparse shared WTA",
            "three matching prior",
            "largest component",
            "512",
            "retains half the graph",
            False,
            competition[0],
        )
    capacity = read("capacity")
    angle = read("angle")
    bounds = read("angle_bounds")
    if capacity:
        six = capacity["six"]
        require(
            six["words"][0][1] == 1024
            and all(p["counts"][-1] == 0 for p in six["panels"].values()),
            "six panel",
        )
        add(
            "capacity",
            "six branches",
            "signed positive diagonal panels",
            "positive survivor",
            "33 ticks",
            "word capacity implies sampled survival",
            False,
            six["panels"],
        )
    if angle and bounds and capacity:
        require(angle["csr"] == capacity["rotation"], "angle wiring")
        for name, panel in bounds.items():
            require(
                all(v == angle["launches"][name][k] for k, v in panel.items()),
                "entry bound",
            )
        add(
            "angle_bounds",
            "angle24",
            "signed and positive samples",
            "sector",
            "64 ticks",
            "first tick captures all sector entries",
            False,
            bounds,
            grade="dyadic enclosure",
        )
        require(
            len(angle["planted"]) == 2 and all(v[1] == "0" for v in angle["planted"]),
            "deadzone",
        )
        add(
            "angle",
            "angle24 plus comparator",
            "box",
            "imaginary sign",
            "first sector frame",
            "single comparator always distinguishes signs",
            False,
            angle["planted"],
            grade="rational",
        )
        mild = angle["sensitivity"][0]
        require(
            all(s[1] is None for s in mild["samples"])
            and any(s[0] for s in mild["samples"]),
            "sensitivity",
        )
        add(
            "angle",
            "angle24",
            "launch noise 1e-12",
            "odd frames",
            "160 ticks",
            "sector membership preserves bit history",
            False,
            mild,
        )
    rail = read("rail")
    trials = read("rail_trials")
    gauge = read("rail_gauge")
    if rail:
        require(
            [v["n"] for v in rail["checks"]] == [3, 5, 8]
            and all(v["energy"] == "61/10000" for v in rail["checks"]),
            "local balance",
        )
        add(
            "rail",
            "carry12",
            "calibrated packet",
            "quadratic sum",
            "12",
            "preserves signal norm",
            True,
            rail["checks"],
            grade="rational",
        )
    if trials and gauge:
        require(
            trials["csr"] == gauge["csr"] and gauge["generators"] == [3, 5, 8, 32],
            "local gauge",
        )
        samples = trials["samples"]
        require(
            abs(samples["control"]["output_ratio"] - 1) < 1e-11
            and samples["localized"]["output_ratio"] < 0.95
            and samples["alternating"]["output_ratio"] > 1.004,
            "background",
        )
        add(
            "rail_trials",
            "carry12",
            "off background",
            "quadratic sum",
            "768",
            "preserves signal norm",
            False,
            [samples[k] for k in ("localized", "alternating")],
        )
        add(
            "rail_gauge",
            "carry12",
            "one reference shifted",
            "reference normalized sum",
            "1",
            "reference normalization restores conservation",
            False,
            gauge["normalized_ratio"],
            grade="rational",
        )
        add(
            "rail_gauge",
            "carry12",
            "independent site flips",
            "signed incidence",
            "one update",
            "local orientation symmetry",
            True,
            gauge["generators"],
            grade="compiled incidence",
        )
    current = read("rail_current")
    if current:
        logs = current["logs"]
        witness = logs[0]["original"]
        require(
            len(logs) == 5
            and witness["v"] == "9/41"
            and witness["norm_velocity"][:2] == ["1", "-7/25"],
            "centroid",
        )
        add(
            "rail_current",
            "carry12",
            "calibrated compact packets",
            "norm centroid",
            "first two shifts",
            "norm centroid moves at P/E",
            False,
            witness,
            grade="rational",
        )
        add(
            "rail_current",
            "carry12",
            "calibrated compact packets",
            "energy moment with seam flux",
            "10 shifts",
            "energy centroid moves at P/E",
            True,
            current["seam"],
            grade="rational",
        )
    medium = read("medium")
    response = read("medium_response")
    if medium and response:
        clean = [s for s in medium["logs"] if "error" in s]
        require(
            len(clean) == 8 and max(s["error"] for s in clean) < 1e-11,
            "stationary reference",
        )
        probes = response["controls"]
        for s in probes:
            enabled = s["m"] != 0 and s["emit"] and s["back"]
            value = max(t[3] for t in s["values"])
            require(value > 2e-4 if enabled else value < 1e-12, "turn control")
        exits = [s for s in response["single"] if s["m"] and s["n"] in (31, 32)]
        require(
            len(exits) == 4 and all(s["fail"] is not None for s in exits),
            "reference disturbance",
        )
        add(
            "medium_response",
            "reference21",
            "local 1e-7 reference shift",
            "positive rails",
            "1800",
            "homogeneous orbit implies perturbation persistence",
            False,
            exits,
        )
        alternates = [s[:4] for s in response["spectra"] if s[2] == -1]
        require(
            len(alternates) == 12 and min(v[3] for v in alternates) > 1.009,
            "alternating",
        )
        add(
            "medium_response",
            "reference21",
            "shunt only",
            "alternating radius",
            "one tick",
            "turn feedback required for growth",
            False,
            [v for v in alternates if v[0] == 0],
            grade="binary64 tangent",
        )
        add(
            "medium_response",
            "reference21",
            "signed return",
            "remote turn",
            "16",
            "wave can change remote turn",
            True,
            [s for s in probes if s["m"] and s["emit"] and s["back"]],
        )
    seven = read("medium_seven_control")
    long = read("medium_long")
    disturbances = read("medium_seven")
    if seven and long and disturbances:
        require(
            seven[0]["rho"] < 0.977
            and seven[1]["rho"] > 1
            and all(
                s["error"] < 1e-11 and s["stripe"] - s["uniform"] > 0.35 for s in seven
            ),
            "same field",
        )
        add(
            "medium_seven_control",
            "reference21 square7",
            "uniform versus ++--",
            "wave energy",
            "1024",
            "field determines wave energy",
            False,
            seven,
        )
        contrast = [r for r in long if r["kind"] == "uniform" and r["n"] == 64]
        require(
            len(contrast) == 3 and all(0.00340 < s["rate"] < 0.00341 for s in contrast),
            "long response",
        )
        witnesses = [
            s
            for s in disturbances
            if s["m"] == -1 and s["n"] == 64 and s["mode"] in ("reference", "wave")
        ]
        require(
            len(witnesses) == 2 and all(s["history"][-1][3] > 0.04 for s in witnesses),
            "localized growth",
        )
        add(
            "medium_seven",
            "reference21 square7",
            "minus h=.04 N64",
            "field spread",
            "4096",
            "alternating damping ensures small response",
            False,
            witnesses,
        )
    rank_data = read("local_rank")
    if rank_data:
        rows = rank_data["rows"]
        require(
            len(rows) == 21
            and all(r["rank"] == r["mixed"] + r["quadratic"] for r in rows),
            "rank",
        )
        for g, rule in ((0, "carry12"), (7, "reference21 square7"), (8, "reference21")):
            add(
                "local_rank",
                rule,
                "paired reduced phase-independent jet",
                "mixed conservation",
                "spans 0..6",
                "nonzero local wave Hessian extends",
                False,
                [r for r in rows if r["g"] == g],
                grade="exact rank",
            )
    reciprocal = read("reciprocal")
    weak = read("reciprocal_weak")
    if reciprocal and weak:
        for row in reciprocal["rows"]:
            sign = row["sign"]
            rule = f"carry reciprocal {sign}"
            require(
                row["exact"][:2] == [1, 1] and (row["exact"][2] == 1) == (sign == 0),
                "power contrast",
            )
            add(
                "reciprocal",
                rule,
                "two packet guard",
                "sum k/v²",
                "tick 3",
                "normalized sum unchanged",
                sign == 0,
                row["exact"],
                grade="rational",
            )
        for row in weak:
            require(
                abs(
                    row["weak"][1][-1]
                    - 0.64 * 0.04 * (18 + 16 * reciprocal["U"]) * row["sign"]
                )
                < 1e-5,
                "cubic echo",
            )
        broken = [s for s in weak[0]["held"] if s["fail"]]
        require(len(broken) == 2 and all(s["eps"] > 0 for s in broken), "guard")
        add(
            "reciprocal_weak",
            "carry reciprocal -1",
            "one-site amplitude error",
            "positive rails",
            "16384",
            "uniform persistence extends to tested perturbations",
            False,
            broken,
        )
    products = read("product")
    trials = read("product_trials")
    if products and trials:
        require(
            products["rows"][0]["totals"] == products["rows"][1]["totals"]
            and max(t["error"] for t in trials) < 1e-10,
            "transport",
        )
        require(
            max(trials[0]["feedback"]) < 1e-12 and min(trials[1]["feedback"]) > 0.0001,
            "feedback",
        )
        add(
            "product_trials",
            "product8",
            "paired nonuniform packet",
            "normalized transport",
            "4096",
            "feedback changes normalized wave above 1e-10",
            False,
            [t["feedback"] for t in trials],
        )
    bank = read("two_bank")
    if bank:
        full, *cuts = bank["logs"]
        t = full["trace"]
        require(
            min(t[9]["h"]) > 3e-6
            and t[10]["mixed"] > 1e-7
            and max(t[11]["change"]) < -3e-9
            and min(t[11]["outer"]) > 3e-9,
            "precontact",
        )
        require(
            all(max(r["mixed"] for r in cut["trace"][:12]) < 1e-12 for cut in cuts),
            "cuts",
        )
        add(
            "two_bank",
            "product23",
            "gap 13",
            "normalized power",
            "11",
            "wave overlap required for transport response",
            False,
            t[9:12],
        )
    sign = read("sign_family")
    active = read("sign_launch")
    if sign and active:
        choices = sign["solutions"]
        turning = [r for r in choices if r["turn"]]
        require(
            len(choices) == 640
            and len(turning) == 256
            and all(r["g"] == 1 for r in turning),
            "turn family",
        )
        require(active["logs"][0]["worst"] < 1e-13, "launch")
        kick = active["logs"][2]
        require(
            kick["kind"] == "global" and kick["eps"] == 1e-6 and kick["worst"] > 1e-8,
            "field response",
        )
        add(
            "sign_family",
            "product23 sign family",
            "orthogonal at 2^-16",
            "field dependent turn",
            "coefficient census",
            "turning requires g=1",
            True,
            {"turning": len(turning), "eligible": len(choices)},
            grade="integer census",
        )
        add(
            "sign_launch",
            "product23",
            "homogeneous near launch",
            "field",
            "2048",
            "global amplitude perturbation leaves h unchanged",
            False,
            kick,
        )
    variation = read("clock_variation")
    if variation:
        panel = variation["rows"]
        require(
            len(panel) == 8
            and all(p["margin"] > 0 and p["logs"][-1]["t"] == 12288 for p in panel),
            "variational scope",
        )
        for p in panel:
            row = p["logs"][-1]
            require(
                len(p["labels"]) == 7 * len(p["sides"])
                and row["gain"] >= max(row["individual"]),
                "restricted norm",
            )
            add(
                "clock_variation",
                "new128 pair",
                str((p["mode"], p["sides"])),
                "occupied tangent",
                "12288 post launch",
                "sampled subspace nonexpanding",
                row["gain"] <= 1,
                {
                    "gain": row["gain"],
                    "turn": row["individual"][2],
                    "outer": row["outer"],
                },
                grade="restricted tangent",
            )
    from .dark_escape import PIN as escape_pin
    from .dark_escape import certificate as escape_proof

    hashes["darkescape"] = escape_pin
    add(
        "darkescape",
        "nominal new128 infinite line",
        "sufficiently weak nonzero B x(-22), y(22) real only",
        "small registered tube",
        "eventual",
        "indefinite confinement",
        False,
        escape_proof(),
        grade="conditional occupied forced cone",
    )
    from fractions import Fraction as Rational

    from .dark_escape import LOCAL_PIN, MOVIES, local_certificate
    from .diameter import PIN as diameter_pin
    from .diameter import verify as diameter_bounds
    from .fast_stock import PIN as fast_pin
    from .fast_stock import atom_screen
    from .stock_filter import SPEED_PIN, Recovery, caps, certificates
    from .strip_bound import PIN as strip_pin
    from .strip_bound import review as strip_table

    hashes["diameter"] = diameter_pin
    width, slack, stock = diameter_bounds()
    add(
        "diameter",
        "nominal synchronized negative23 line",
        "weak B22",
        "occupied pair separation",
        "common subsequence",
        "simultaneous positive stocks at opposite 7/9",
        width >= Rational(14, 9),
        {"width": str(width), "min_slack": float(slack), "stock": str(stock)},
        grade="conditional moving ramps",
    )
    from .fabric_freeze import ROOT as proof_root
    from .fabric_freeze import pinned as verify_receipt

    hashes["slowtail"] = (
        "d108caea118fc59aab9d16e054e0e60c5b58c68e921469bf675068f2c5ab8ba8"
    )
    kernel = verify_receipt(
        proof_root / "work/geodesic_correspondence/slowtail/audit.json",
        hashes["slowtail"],
    )
    require(
        kernel["edge"] == ["-7/25", "24/25"]
        and kernel["prefix"][:4] == ["0", "4/5", "0", "36/125"],
        "return kernel",
    )
    # The finite receipt checks conventions only. Both implications are analytical.
    for extra, key in (
        ("", "nonvanishing dyadic mean square residual"),
        (" and combined norm limit", "failure of strong scattering"),
    ):
        add(
            "slowtail",
            "negative23 infinite line",
            "permanently free fixed exteriors, bounded norm, signed U(N)=O(sqrt N) per side"
            + extra,
            "backward free images of normalized class waves",
            "infinite time",
            key,
            False,
            {
                "kernel_controls": kernel,
                "endpoint": "signed cross average",
                "additional_condition": extra,
            },
            grade="conditional free exterior",
        )

    from .edge_filter import ANTI, PREP, minimum_gain_squared

    hashes["slowtail_filter"] = (
        "9aa8b34b0d5a4b1b8fe37979cd4a17297f4b1d30323ebcba39b9952b7d268ae4"
    )
    edge = verify_receipt(
        proof_root / "work/geodesic_correspondence/edgefilter/audit.json",
        hashes["slowtail_filter"],
    )
    require(
        edge["edges"] == 4
        and Rational(edge["gain"]) == Rational(14, 25)
        and minimum_gain_squared(tuple(map(Rational, edge["blind_filter"]))) == 0,
        "edge controls",
    )
    gain = minimum_gain_squared(ANTI)
    require(gain == Rational(14, 25) ** 2, "four-walk gain")
    for extra, key in (
        ("", "nonvanishing dyadic mean square residual"),
        (" and combined norm limit", "failure of strong scattering"),
    ):
        add(
            "slowtail_filter",
            "negative23 infinite line",
            PREP + extra,
            "anti-return test on normalized class waves",
            "infinite time",
            key,
            False,
            {
                "edge_gain_squared": str(gain),
                "raw_port": "allowed for exact antiperiodic reference",
                "additional_condition": extra,
            },
            grade="conditional band edge filter",
        )

    from .edge_filter import POWER_OBS, POWER_PIN, POWER_PREP, power_controls

    hashes["edgepower"] = POWER_PIN
    add(
        "edgepower",
        "nominal synchronized negative23 line",
        POWER_PREP,
        POWER_OBS,
        "infinite time",
        "positive zero-speed remainder",
        False,
        {
            "controls": power_controls(),
            "limit": "local return supplies combined norm limit",
            "scope": "prescribed free-cut clouds do not establish autonomous production",
        },
        grade="conditional unsigned accounting",
    )

    from .edge_matrix import FIELD_OBS, FIELD_PIN, FIELD_PREP

    hashes["edgefield"] = FIELD_PIN
    field = verify_receipt(
        proof_root / "work/geodesic_correspondence/edgefield/audit.json", FIELD_PIN
    )
    require(
        field["field_ticks"] == [1, 3, 5, 7]
        and field["ppb"] < 10**6
        and Rational(field["radius"]) == Rational(2, 10**9),
        "occupied threshold",
    )
    add(
        "edgefield",
        "nominal synchronized negative23 line",
        FIELD_PREP,
        FIELD_OBS,
        "infinite time",
        "positive zero-speed remainder",
        False,
        {"transfer": field, "limit": "local return supplies combined norm limit"},
        grade="conditional field accounting",
    )

    hashes["couplededge"] = (
        "76d8d8af8c7c2ad026ba5c71b7b49fc662e8bcb73b8ec1f349b121b43d2f073a"
    )
    coupled = verify_receipt(
        proof_root / "work/geodesic_correspondence/couplededge/audit.json",
        hashes["couplededge"],
    )
    res = coupled["result"]
    require(
        coupled["rows"] == 2352
        and coupled["beta_inverse"] == ["527/625", "336/625"]
        and Rational(coupled["radius"]) == Rational(2, 10**9)
        and Rational(res["factor"])
        == Rational(res["rounding"])
        + Rational(res["variation"])
        + Rational(res["exterior"]) / 10
        < Rational(5237, 10**6),
        "coupled inverse",
    )
    add(
        "couplededge",
        "nominal synchronized negative23 line",
        "weak B22, local registered comparison-box return, cumulative d(t)^4 O(sqrt T)",
        "maximum A radius, field and normalized A component deviation on |j|<=25, both timings",
        "infinite time",
        "positive zero-speed remainder",
        False,
        {
            "certificate": coupled,
            "rate": "local O(t^(-1/8)) sufficient",
            "limit": "combined exterior norm from local return",
        },
        grade="conditional coupled accounting",
    )

    from . import beat_channels

    hashes["beatspectrum"] = beat_channels.PIN
    for (parity, line), row in beat_channels.verify().items():
        add(
            "beatspectrum",
            "nominal synchronized negative23 line",
            beat_channels.PREP,
            beat_channels.OBS,
            "spectral support",
            f"parity {parity} {line}",
            row["travel"],
            {
                "cosine_e7": row["cosine"],
                "absolute_sites_per_walk_e7": row.get("speed"),
                "sign_contrast": line in ("sum", "difference"),
                "emission": "unresolved",
            },
            grade=beat_channels.GRADE,
        )

    fast = read("fast4_check")
    if fast:
        for row in beat_channels.fast_fourth(fast):
            add(
                "fast4_check",
                "nominal synchronized negative23 line",
                beat_channels.FAST_PREP,
                beat_channels.FAST_OBS,
                "perturbative coefficients",
                f"fast parity {row['parity']} localized continuation",
                False,
                {
                    "certificate": beat_channels.FOURTH_PIN,
                    "real_amplitude_e8": row["mod_e8"],
                    "speed_e8": row["speed_e8"],
                    "limit": "no claim for a finite launch, irregular branches or other frequencies",
                },
                grade="conditional fourth harmonic",
            )
    from . import mode_chart

    slow = read("slow_check")
    if fast and slow:
        hashes["modechart"] = mode_chart.PIN
        add(
            "modechart",
            "nominal synchronized negative23 line",
            mode_chart.PREP,
            mode_chart.OBS,
            "local invariant chart",
            "tangent can carry probe",
            False,
            mode_chart.verify(fast, slow),
            grade=mode_chart.GRADE,
        )
        hashes["chartcost"] = mode_chart.COST_PIN
        directions = mode_chart.cost_checks()
        for key in (
            "delta times (1 + coefficient norm) tends to zero",
            "delta times sqrt(1 + wave support radius) tends to zero",
        ):
            add(
                "chartcost",
                "nominal synchronized negative23 line",
                mode_chart.COST_PREP,
                mode_chart.COST_OBS,
                "sequence of terminal coefficients",
                key,
                False,
                {
                    "directions": directions,
                    "limit": "existential constants only, no single-box cutoff",
                },
                grade="conditional asymptotic cost",
            )
        for order, direction, threshold in (
            (1, "slow", Rational(2, 3)),
            (3, "fast", Rational(1, 2)),
            (3, "slow", Rational(1, 2)),
        ):
            add(
                "chartcost",
                "nominal synchronized negative23 line",
                f"localized invariant C^{order},alpha chart, ambient alpha > {threshold}",
                mode_chart.OBS,
                "local invariant chart",
                f"{direction} tangent projection possible",
                False,
                {"critical": "strict threshold only", "chart": mode_chart.PIN},
                grade="conditional Holder obstruction",
            )
        from . import retention_window

        retention_window.register(add, hashes)
        from . import entry_cost, lasting, paired_write, sender, write_balance

        write_balance.register(add, hashes)
        entry_cost.register(add, hashes)
        sender.register(add, hashes)
        paired_write.register(add, hashes)
        lasting.register(add, hashes)
        from . import (
            branch_scope,
            clock_scope,
            collective,
            comb_check,
            field_scope,
            ground_packet,
            joint_ledger,
            linear_scope,
            local_front,
            pair_evidence,
            phase_count,
            sign_scope,
            translation_check,
        )

        phase_count.register(add, hashes)
        ground_packet.register(add, hashes)
        local_front.register(add, hashes)
        pair_evidence.register(add, hashes)
        collective.register(add, hashes)
        sign_scope.register(add, hashes)
        branch_scope.register(add, hashes)
        clock_scope.register(add, hashes)
        field_scope.register(add, hashes)
        linear_scope.register(add, hashes)
        translation_check.register(add, hashes)
        comb_check.register(add, hashes)
        ledger_snapshot = joint_ledger.ledger()
    projections = read("beat_check")
    if projections:
        pin = "d34a2c639543d1cdfa5d4aef31bc097dd2e8f98fb3a3af371b81ff53f4b32a7c"
        forced = verify_receipt(
            proof_root / "work/geodesic_correspondence/beatport/audit.json", pin
        )
        require(len(forced) == 2, "beat parities")
        for parity, (trial, box) in enumerate(
            zip(projections["rows"], forced, strict=True)
        ):
            require(
                trial["parity"] == box["parity"] == parity
                and trial["residual"] < 1e-13
                and Rational(box["defect"]) < 1
                and Rational(box["error"]) < Rational(1, 10**6),
                "forced sum",
            )
            bands = {(s, l): (lo, hi) for s, l, lo, hi in box["outward_e6"]}
            measured = {(s, l): v for s, l, v in trial["outputs"]}
            require(
                bands.keys() == measured.keys() == {(-1, 0), (-1, 2), (1, 0), (1, 2)}
                and all(
                    0 < lo <= measured[k] * 10**6 <= hi for k, (lo, hi) in bands.items()
                ),
                "outward projections",
            )
            add(
                "beat_check",
                "nominal synchronized negative23 line",
                "coherent projected fast and slow equal superpositions, half sign contrast",
                "forced quadratic sum response",
                "all blocks",
                f"parity {parity} uniformly bounded total l2",
                False,
                {
                    "certificate": pin,
                    "real_amplitudes": trial["outputs"],
                    "scope": "no native late-time conclusion",
                },
                grade="conditional forced spectrum",
            )

    causal = read("beat_causal")
    if causal:
        from .beat_causal import plan as frozen_plan

        require(
            causal["plan"] == frozen_plan
            and causal["worst_native"] < 1e-12
            and causal["guard"] > 0.01,
            "finite beat controls",
        )
        results = [z for row in causal["runs"] for z in row["windows"][-1]["results"]]
        require(len(results) == 16 and len(causal["runs"]) == 6, "finite comparisons")
        for key, value in (
            ("all within stationary intervals", all(z["inside"] for z in results)),
            ("all within ten percent", all(abs(z["relative"]) <= 0.1 for z in results)),
            (
                "outer phase closer to outward",
                all(abs(z["phase_err"]) < abs(z["inward_err"]) for z in results),
            ),
            (
                "global and mixed sign nulls",
                all(
                    r["overall_sign"] == 0
                    and (r["label"] != "mixed" or r["normalized_peak"] == 0)
                    for r in causal["runs"]
                ),
            ),
        ):
            add(
                "beat_causal",
                "nominal synchronized negative23 line",
                "finite parity trial superpositions",
                "Hann fit on signed outward rails",
                "walks 512 through 1023",
                key,
                value,
                causal["summary"],
                grade="binary64 active reduction with native spot checks",
            )

    from .fast_stock import quantile_screen

    hashes["faststock"] = fast_pin
    for v, cap in ((Rational(601, 1000), 0), (Rational(2, 3), Rational(342, 1000))):
        verdict = quantile_screen(
            [(1, 0, v, cap)],
            nominal_weak_line=True,
            scaling_limit="joint space-time limit",
            observable="interior quantile derivative",
        )
        add(
            "faststock",
            "nominal synchronized negative23 line",
            "weak B22",
            "interior quantile derivative",
            "joint space-time limit",
            f"speed {v} with atom at most {cap}",
            verdict == "unresolved",
            {"verdict": verdict},
            grade="conditional local transport bound",
        )
    for speed in (Rational(601, 1000), Rational(2, 3), -Rational(2, 3)):
        verdict = atom_screen(
            {speed: 0}, nominal_weak_line=True, convergence="whole occupied sequence"
        )
        add(
            "faststock",
            "nominal synchronized negative23 line",
            "weak B22",
            str(speed),
            "whole occupied weak limit",
            "atomless support point",
            verdict == "unresolved",
            {"verdict": verdict},
            grade="conditional weak limit",
        )
    hashes["stockstrip"] = strip_pin
    for mass, d in strip_table():
        add(
            "stockstrip",
            "nominal synchronized negative23 line",
            "weak B22",
            "side stock " + str(mass),
            "all sufficiently late walks",
            "positive outward limsup above max(sigma,D)",
            False,
            {"M": str(mass), "D": str(d)},
            grade="conditional total stock",
        )
    hashes["speedcap"] = SPEED_PIN
    for power, velocity in caps():
        add(
            "speedcap",
            "phase0 negative23 synchronized line",
            "sufficiently weak nonzero real B22 only",
            str(power),
            "eventual outward cone",
            "positive occupied power strictly beyond max(sigma,d)",
            False,
            {"cap": str(power), "d": str(velocity)},
            grade="conditional tilted walk",
        )
    pins = certificates()
    hashes.update(pins)
    for name, single, vel in (
        ("one limiting velocity", True, None),
        ("all stationary", False, (0, 0)),
        ("right only", False, (0, 1)),
        ("left only", False, (-1, 0)),
    ):
        screen = Recovery(True, True, True, True, True, True, single, vel)
        require(screen.screen() == "exclude full recovery", "sourcefront")
        add(
            "throughfront",
            "phase0 negative23 synchronized line",
            "sufficiently weak nonzero real B22 only",
            name,
            "asymptotic",
            "localized products exhaust occupied stock",
            False,
            pins,
            grade="conditional moving source",
        )
    hashes["localexit"] = LOCAL_PIN
    for movie in MOVIES:
        for tag in (
            "unshifted",
            "constant nonzero integer shift with global closeness",
        ):
            add(
                "localexit",
                "nominal new128 infinite line",
                "pure nonzero Q weak limit",
                movie,
                "16 ticks around onset",
                tag + " repetition",
                False,
                local_certificate(),
                grade="conditional occupied forced cone",
            )
    dark = read("dark_history")
    if dark:
        from .dark_history import receipt

        require(receipt() == dark["slow_ratio"], "early slow null")
        for key in ("fast retains sign", "early slow zero persists"):
            add(
                "dark_history",
                "new128 negative weak dark probes",
                "real B x at -22 and y at 22",
                "quadratic projection",
                "t8 to t96",
                key,
                False,
                dark,
                grade="conditional nonzero ray",
            )
    remote = read("remote_match")
    if remote:
        for rec in remote["records"][2:]:
            add(
                "remote_match",
                "new128 remote derivative",
                str(rec["side"]),
                "guarded phase",
                "t0",
                "two directions separated across ring sizes",
                rec["ring_difference"] < rec["projection"][1],
                rec["projection"],
                grade="finite numerical",
            )
            add(
                "remote_match",
                "new128 remote derivative",
                str(rec["side"]),
                "guarded phase",
                "t8",
                "native error below second singular value",
                rec["native_error"] < rec["projection"][1],
                rec["native_error"],
                grade="finite numerical",
            )
    masks = read("turn_masks")
    if masks:
        counts = masks["census"]
        require(
            counts["total"] == 2**17
            and counts["excluded"] == sum(counts["cuts"]) == 108312,
            "mask screen",
        )
        add(
            "turn_masks",
            "negative product23 active A",
            "17 central signs",
            "t0 only",
            "four walks",
            "all masks eligible",
            False,
            counts,
            grade="exact conditional census",
        )
    turns = read("turn_floor")
    if turns:
        from .turn_floor import floor

        for label in ("clock", "phase"):
            row = turns[label]
            launch = row["launch"]
            add(
                "turn_floor",
                "negative product23 active A",
                label,
                "t0 only",
                "four walks",
                "launch permits anti-return",
                launch["eligible"],
                launch,
                grade="conditional wedge and empty odd A",
            )
            for mode, defect in (("observed", row["defect"]), ("exact", 0.0)):
                minimum = floor(row["D"], defect)[1]
                add(
                    "turn_floor",
                    "negative product23 active A",
                    label,
                    mode,
                    "four walks",
                    "peak permits return defect",
                    bool(row["peak"] + 1e-12 >= minimum),
                    dict(minimum=minimum, **row),
                    grade="necessary only",
                )
    first = read("first_return")
    if first:
        for row in first["rows"]:
            require(row["error"] < 1e-13, "link forecast")
            add(
                "first_return",
                "negative product23 link",
                "prior traffic" if row["mixed"] else "empty exterior",
                "cut at tick two",
                "tick four",
                "measurable return",
                row["drop"] > 1e-12,
                row,
                grade="finite replay",
            )
    mergers = read("radius_kernel")
    if mergers:
        for row in mergers["rows"]:
            if row["k"] is None:
                require(
                    row["floor"] > 0 and row["P"][0] != row["P"][1], "merger checks"
                )
                add(
                    "radius_kernel",
                    "negative product23 periodic",
                    str(row["n"]),
                    "all 23 outputs",
                    "tick one",
                    "two inputs distinguished",
                    bool(row["sites"]),
                    row,
                    grade="exact native",
                )
            else:
                k = row["k"]
                require(row["trace"][k + 1][1] > 0, "resolved return")
                add(
                    "radius_kernel",
                    "negative product23 compact patch",
                    str(k),
                    "center",
                    "ticks 1 through k+1",
                    "center alone distinguishes",
                    any(q[1] > 0 for q in row["trace"][: k + 1]),
                    {"k": k, "first": row["trace"][k + 1]},
                    grade="exact first step and finite cone",
                )
    selection = read("mirror_selection")
    if selection:
        from .mirror_selection import Selection

        scope = Selection(**selection["scope"])
        for record in selection["rows"]:
            if "filtered" in record:
                require(
                    record["error"] < 1e-11
                    and max(map(abs, record["ordinary"])) < 1e-11,
                    "lag check",
                )
                add(
                    "mirror_selection",
                    "paired flash negative23",
                    "mirrored odd gap",
                    "positive H times 1 plus or minus cosine",
                    "A2 vs free",
                    "both filtered energies unchanged",
                    max(map(abs, record["filtered"])) <= 1e-11,
                    {"args": record["args"], "changes": record["filtered"]},
                    grade="finite replay",
                )
        add(
            "mirror_selection",
            "free scalar finite Laurent",
            "all mirrored gaps and no compensation",
            "reflection and parity invariant with affine H divisor",
            "all gaps",
            "independent scalar survives",
            scope.restriction() != "multiple of H",
            selection["scope"],
            grade="conditional deduction",
        )
    paired_flashes = read("flash_selection")
    if paired_flashes:
        require(len(paired_flashes["rows"]) == 33, "pair coverage")
        for row in paired_flashes["rows"]:
            gap = row["args"][0]
            add(
                "flash_selection",
                "paired flash negative23",
                str(gap),
                "h events",
                "through tick 256",
                "no later flash",
                row["one"],
                {"args": row["args"], "events": row["events"]},
                grade="finite replay",
            )
            if gap % 2 == 0:
                add(
                    "flash_selection",
                    "paired flash negative23",
                    str(gap),
                    "joint drift",
                    "A0 to A2",
                    "original coefficient -2",
                    row["original_even_hit"],
                    {
                        "args": row["args"],
                        "actual": row["observed"],
                        "predicted": row["formula"],
                        "kernel": row["delta"][-1],
                    },
                    grade="kernel and native",
                )
    positive = read("positive_offset")
    if positive:
        from .positive_offset import CenterScope

        require(
            len(positive["rows"]) == 18
            and all(r["shift"] > 0 for r in positive["rows"]),
            "positive weights",
        )
        requirement = CenterScope(**positive["scope"]).obstruction()
        if requirement:
            add(
                "positive_offset",
                "negative product23 one flash",
                "both reader signs and absent",
                "nonzero positive weak reader weight",
                "affine free and reference histories",
                "zero intercept contrast",
                False,
                positive["scope"],
                grade="conditional deduction",
            )
    offsets = read("offset_review")
    if offsets:
        require(
            len(offsets["rows"]) == 2 and len(offsets["exact"]) == 3, "matched launch"
        )
        for row in offsets["rows"]:
            add(
                "offset_review",
                "negative product23 single flash",
                "matched trigger or translated trigger",
                "reader E P N and free drift",
                "A4",
                "equal invariants imply equal centers",
                abs(row["A4"]) < 1e-11,
                {
                    "mirrored": row["mirror"],
                    "shift": row["A4"],
                    "free_error": row["native_free"][0],
                },
                grade="finite replay",
            )
    compact = read("compact_read")
    if compact:
        require(
            len(compact["rows"]) == 4
            and sum(r["exact_equal"] for r in compact["rows"]) == 1,
            "exact equality",
        )
        for row in compact["rows"]:
            if row["exact_equal"]:
                add(
                    "compact_read",
                    "negative product23 compact words",
                    "u=-f",
                    "matched E,P,N and h histogram",
                    "free diagnostic at A8",
                    "totals determine free drift",
                    row["drift_split"] == 0,
                    {"split": row["drift_split"], "native": row["native_split"]},
                    grade="rational stencil",
                )
    balanced = read("balanced_read")
    if balanced:
        require({q["offset"] for q in balanced["rows"]} == {0, 0.2}, "orientations")
        for row in balanced["rows"]:
            require(
                max(row["checks"].values()) < 1e-12
                and max(row["errors"].values()) < 1e-12,
                "balanced replay",
            )
            add(
                "balanced_read",
                "negative product23 ring24",
                "balanced words",
                "spatial two-point sums through B7 and h7 histogram",
                "odd A10 modulo dihedral",
                "summaries determine reader",
                row["distances"]["odd_reader"] < 1e-12,
                {"offset": row["offset"], "distances": row["distances"]},
                grade="native diagnostic",
            )
            add(
                "balanced_read",
                "negative product23 ring24",
                "balanced words",
                "even h7 exchange",
                "A10",
                "exchange readers and preserve writers",
                max(row["checks"][k] for k in ("odd_swap", "even_hold")) < 1e-12,
                {"offset": row["offset"], "checks": row["checks"]},
                grade="native diagnostic",
            )
    transfer = read("sign_score")
    if transfer:
        require(len({r["id"] for r in transfer["rows"]}) == 16, "sign panel")
        for row in transfer["rows"]:
            require(row["wide"] < 1e-12, "halo replay")
            add(
                "sign_score",
                "negative product23 sign port",
                row["family"],
                "nine h7 readings",
                "tick 10",
                "frozen sign and current transfer",
                all(q["passed"] == q["total"] for q in row["score"].values()),
                {"id": row["id"], "score": row["score"]},
                grade="frozen forecast",
            )
            if min(row["truth"]["signs"]) < 0:
                for label in ("reader", "writer"):
                    add(
                        "sign_score",
                        "negative product23 sign port",
                        row["family"],
                        label,
                        "tick 10",
                        "unchanged by h7 restoration",
                        row[label + "_gap"] <= 1e-12,
                        {
                            "id": row["id"],
                            "gap": row[label + "_gap"],
                            "reader_vs_plus": row["restore_error"],
                        },
                        grade="native diagnostic",
                    )
    latent = read("latent_turn")
    if latent:
        require(
            len(latent["rows"]) == 8 and len({r["ratio"] for r in latent["rows"]}) == 1,
            "one flash ratio",
        )
        from .link_scope import LinkScope

        scope = LinkScope(True, True, True, True, True, True)
        add(
            "latent_turn",
            "relative paired link",
            "continuous finite-range on full weak product",
            "free E,P and zero mixed compensation including correlations",
            "independent site signs and identity exterior",
            "nonidentity relative map allowed",
            scope.requirement() != "identity",
            vars(scope),
            grade="conditional deduction",
        )
        for row in latent["rows"]:
            n = row["n"]
            observed = row["base"]
            require(
                observed["first"] == 4 * n + 9
                and observed["pre"] < latent["threshold"],
                "revealed power",
            )
            add(
                "latent_turn",
                "negative product23 one flash",
                str(n),
                "site power through first split minus one",
                "through tick " + str(4 * n + 8),
                "earlier equal power forces zero mixed current change",
                row["ep"] == 0,
                {
                    "n": n,
                    "ratio": row["ratio"],
                    "conditional_current": row["ep"],
                    "native_reveal": observed["A"],
                    "raw_current": observed["raw_mixed"],
                    "cut_current": row["turn"]["raw_mixed"],
                },
                grade="conditional rational walk",
            )
    joint = read("joint_turn")
    if joint:
        require(len(joint["rows"]) == 24, "simultaneous panel")
        for row in joint["rows"]:
            mode = row["mode"]
            expected = {"base": (5, 6, 7), "turn": (7, 8, 9), "emit": (7, 8, None)}[
                mode
            ]
            require(
                row["ref_error"] < 1e-14
                and row["h_through6"] < 1e-14
                and len(row["times"]) == 6
                and all(
                    (q["power"], q["a_power"], q["h"]) == expected for q in row["times"]
                ),
                "record ordering",
            )
            for idx, quantity in enumerate("EP"):
                add(
                    "joint_turn",
                    "negative product23 simultaneous",
                    mode,
                    "matched medium through t2",
                    "A0 to A2",
                    quantity + " has zero mixed contrast",
                    abs(row["contrast"][idx]) < 1e-14,
                    {
                        "link": row["link"],
                        "axis": row["axis"],
                        "uneven": row["uneven"],
                        "delta": row["contrast"][idx],
                    },
                    grade="native diagnostic",
                )
    charge = read("charge_check")
    if charge:
        from fractions import Fraction as Ratio

        for row in charge["rows"]:
            for target in ("E", "P"):
                bound = Ratio(row["lower_" + target])
                add(
                    "charge_check",
                    "negative product23 quiet with translated flash tests",
                    "equal occupied class powers",
                    charge["scope"],
                    "free packet",
                    "homogeneous totals determine " + target,
                    bound == 0,
                    {"m": row["m"], "half_range": str(bound), "N": row["total"]},
                    grade="conditional exact packet",
                )
    grain = read("grain_filter")
    if grain:
        from .grain_filter import Fraction, excludes

        add(
            "grain_filter",
            "rational blocks",
            "calibrated truncations",
            grain["scope"],
            "8,368,640",
            "compatible with R+epsilon <=17.665",
            not excludes(
                Fraction(grain["lower"]), 17.665, 0, calibrated=True, weights=(1, 1)
            ),
            {"lower": grain["lower"], "both": grain["bounds"]},
            grade="interval consequence",
        )
        for item in grain["relocated"]:
            add(
                "grain_filter",
                "negative product23 clock",
                item["name"],
                "17-site majority outside cut",
                "sampled 320..2560",
                "export lacks persistent sampled concentration",
                False,
                item,
                grade="finite replay",
            )
    ranks = read("escape_rank")
    if ranks:
        for item in ranks["rows"]:
            add(
                "escape_rank",
                "free paired walk",
                str((item["a"], item["r"])),
                "strict signed exterior either side",
                "first full rank",
                "first at 4r+3",
                item["first"] == 4 * item["r"] + 3,
                {"first": item["first"]},
                grade="integer elimination",
            )
    affine = read("body_affine")
    if affine:
        for row in affine["rows"]:
            require(row["error"] < 1e-10 and len(row["scales"]) == 6, "affine replay")
            for mode in ("center", "free"):
                for q in row["scales"]:
                    add(
                        "body_affine",
                        "negative product23 clock"
                        if mode == "center"
                        else "free paired walk",
                        row["name"],
                        "full power centroid",
                        "registered triples through walk 2560",
                        "interpolation within 1.25 sites",
                        abs(q[mode]) <= 1.25,
                        {"times": q["times"], "delta": q[mode]},
                        grade="finite replay",
                    )
    body = read("body_score")
    if body:
        require(
            len(body["rows"]) == len({r["id"] for r in body["rows"]}) == 8,
            "body coverage",
        )
        for row in body["rows"]:
            require(
                row["checks"]["floor"] > 0 and row["checks"]["exterior_h"] > 0,
                "active body",
            )
            for mode in ("base", "turn", "emit"):
                g = (
                    row["grade"]
                    if mode == "base"
                    else {
                        side + k: v
                        for side, results in row["feedback"].items()
                        for k, v in results[mode]["deviation"].items()
                    }
                )
                scores = [v["future"] for k, v in g.items() if k != "z"]
                require(sum(q["total"] for q in scores) == 922, "temporal coverage")
                add(
                    "body_score",
                    "negative product23 clock",
                    mode,
                    "same launch parity signs",
                    "walks 4 through 80",
                    "match future two-sided export",
                    all(q["passed"] == q["total"] for q in scores),
                    {"id": row["id"], "name": row["name"], "scores": scores},
                    grade="early forecast" if mode == "base" else "feedback diagnostic",
                )
    active = read("active_score")
    if active:
        for scope, count in (("blind", 6), ("development", 2)):
            group = [r for r in active["rows"] if r["scope"] == scope]
            require(
                len(group) == len({r["id"] for r in group}) == count, "active panel"
            )
            for row in group:
                require(
                    row["observed"]["survivors"]["checks"]["hmax"] > 0, "active only"
                )
                for kind in ("full", "fixed_r", "zero_h"):
                    result = (
                        row["original"]["score"]
                        if kind == "full"
                        else row["observed"]["collective"][kind]
                    )
                    score = result["score"]
                    require(
                        {k: q["total"] for k, q in score.items()}
                        == {"p": 80, "far": 243, "power": 81, "moment": 81},
                        "held sample counts",
                    )
                    add(
                        "active_score",
                        "negative product23 active exterior",
                        scope,
                        "two powers and medium at +1",
                        "80 walks",
                        "recover all with " + kind,
                        all(q["passed"] == q["total"] for q in score.values()),
                        {"id": row["id"], "score": score},
                        grade="frozen forecast"
                        if kind == "full"
                        else "retrospective ablation",
                    )
    ports = read("two_port_score")
    if ports:
        require(len(ports["rows"]) == 8, "port panel")
        for row in ports["rows"]:
            add(
                "two_port_score",
                "negative product23 exterior",
                row["scope"],
                "sites 1 and 2, source modulo parity signs",
                "81 walks",
                "two ports recover all held readings",
                all(q["passed"] == q["total"] for q in row["score"].values()),
                {"id": row["id"], "checks": row["checks"], "score": row["score"]},
                grade="frozen forecast",
            )
    phase = read("phase_score")
    if phase:
        require(len(phase["rows"]) == 10, "phase coverage")
        for row in phase["rows"]:
            ok = row["status"] == "read"
            for key, value in [
                ("four columns always read", ok),
                (
                    "issued estimates pass both bounds",
                    ok
                    and all(
                        all(row["score"][k][test])
                        for k in ("products", "delta")
                        for test in ("fixed", "conditional")
                    ),
                ),
            ]:
                if not ok and key == "issued estimates pass both bounds":
                    continue
                add(
                    "phase_score",
                    "new128 graft",
                    row["id"],
                    "12 powers and 4 field readings",
                    "tick 4",
                    key,
                    value,
                    {
                        "name": row["name"],
                        "status": row["status"],
                        "delta": row["truth"]["delta"],
                    },
                    grade="frozen forecast",
                )
    movie = read("full_movie")
    if movie:
        require(len({q["case"] for q in movie["rows"]}) == 4, "native sign panel")
        for q in movie["rows"]:
            require(max(q["errors"].values()) < 1e-12, "native sign controls")
            add(
                "full_movie",
                "new128 graft",
                q["case"],
                "normalized A site powers",
                "tick 4",
                "center sign preserves movie",
                max(map(abs, q["observed"])) < 1e-12,
                q,
                grade="native diagnostic",
            )
    parts = read("parts_review")
    if parts:
        for row in parts["rows"]:
            score = row["original"]["score"]
            p = row["observed"]["survivors"]
            if score["t"] == 6144:
                require(
                    p["01"]["audit"]["error"] < 1e-14 and p["11"]["peak"] > 100,
                    "late controls",
                )
                add(
                    "parts_review",
                    "new128 graft",
                    "6144",
                    "paired medium, sham norms",
                    "8192 after cut10",
                    "orientation alone preserves high gain",
                    p["01"]["peak"] > 100,
                    {
                        "side": score["side"],
                        "peak": {k: v["peak"] for k, v in p.items()},
                    },
                    grade="diagnostic graft",
                )
    grafts = read("graft_review")
    if grafts:
        require(len(grafts["rows"]) == 4, "both sides and times")
        for row in grafts["rows"]:
            score = row["original"]["score"]
            panel = row["observed"]["survivors"]
            require(
                len(panel) == 8 and all(len(v["windows"]) == 8 for v in panel.values()),
                "graft coverage",
            )
            for bits in ("00", "01", "10", "11"):
                gain = [panel[s + bits]["peak"] for s in ("0", "1")]
                add(
                    "graft_review",
                    "new128 graft",
                    str(score["t"]),
                    "fixed h and radii",
                    "8192 after cut10",
                    "paired signal raises peak gain",
                    gain[1] > gain[0],
                    {"side": score["side"], "medium": bits, "peak": gain},
                    grade="diagnostic graft",
                )
    late_result = read("late_review")
    if late_result:
        for row in late_result["rows"]:
            evidence = row["observed"]
            intact = evidence["collective"]["full"]["summary"]["peak_gain"]
            raw = evidence["collective"]["raw"]["summary"]["peak_gain"]
            ratio = evidence["exports"]["pair_over_sham_outside128"]
            require(
                max(intact) < 100 and min(raw) > 100 and min(ratio.values()) > 25,
                "6144 controls",
            )
            add(
                "late_review",
                "new128 pair",
                row["original"]["score"]["name"],
                "signed kick gain",
                "8192 after separation",
                "reset required for peak above 100",
                False,
                {"intact": intact, "raw": raw, "ratios": ratio},
                grade="paired reduction",
            )
    scores = read("port_score")
    if scores:
        for row in scores["rows"]:
            require(
                row["far"]["count"] == 12816 and row["power"]["count"] == 2403,
                "whole trace",
            )
            add(
                "port_score",
                "new128 negative",
                row["name"],
                "matched initial exterior and clipped field",
                "through t1600",
                "signed exterior and contrast within frozen tolerance",
                row["far"]["failed"] + row["power"]["failed"] == 0,
                {
                    "sample": row["name"],
                    "far": row["far"]["worst"],
                    "power": row["power"]["worst"],
                },
                grade="frozen forecast",
            )
    scalar = read("scalar_score")
    if scalar:
        require(len(scalar["rows"]) == 20, "full scalar panel")
        for row in scalar["rows"]:
            add(
                "scalar_score",
                "new128 pair",
                row["name"],
                "parity reset cut10",
                "8192 after reset",
                "scalar predicts both peak and end",
                all(row["hits"]),
                {
                    "name": row["name"],
                    "forecast": row["pred"],
                    "peak": row["peak"],
                    "end": row["end"],
                },
                grade="frozen forecast",
            )
    removed = read("pair_removal")
    reset = read("pair_reset")
    if removed and reset:
        require(len(removed["rows"]) == 20 and len(reset["rows"]) == 12, "paired cuts")
        for t in (0, 1792, 4096):
            for mode in ("full", "cut10", "cut13"):
                pair = [
                    q["trace"][-1]
                    for q in removed["rows"]
                    if q["t"] == t and q["mode"] == mode
                ]
                require(
                    len(pair) == 2 and all(q[0] == 8192 for q in pair),
                    "two surviving sides",
                )
                if mode == "full":
                    baseline = pair
                    continue
                slip = pair[1][5] - pair[0][5]
                add(
                    "pair_removal",
                    "new128 pair",
                    f"remove at {t} {mode}",
                    "state gain",
                    "8192 after cut",
                    "both endpoint gains exceed intact",
                    all(x[1] > y[1] for x, y in zip(pair, baseline, strict=True)),
                    {"rows": pair, "slip": slip},
                    grade="paired reduction",
                )
    paired = read("clock_challenge")
    late = read("pair_late")
    kicks = read("pair_long_kicks")
    if paired and late and kicks:
        import math

        chosen = paired["winner"]
        require(
            (chosen["d"], chosen["t"]) == (24, 2) and len(paired["panel"]) == 64,
            "selected panel",
        )
        x = late["series"]
        phases = [math.atan2(r[9], r[8]) - math.atan2(r[4], r[3]) for r in x]
        slip = sum(
            math.remainder(b - a, 2 * math.pi) for a, b in itertools.pairwise(phases)
        )
        powers = min(min(r[1], r[6]) for r in x)
        require(
            x[-1][0] == 12288 and powers > 2 and slip > 2 * math.pi, "localized slip"
        )
        gains = [r["history"][-1][9] for r in kicks["rows"]]
        require(
            len(gains) == 4
            and all(
                r["history"][-1][0] == 12288 and "failed" not in r
                for r in kicks["rows"]
            ),
            "both sides",
        )
        for key, value in (
            ("two local powers above two", powers > 2),
            ("no full relative slip", abs(slip) < 2 * math.pi),
            ("both sampled kicks nonamplified", max(gains[:2]) <= 1),
        ):
            add(
                "pair_late" if "kick" not in key else "pair_long_kicks",
                "new128 pair",
                "selected d24 phase 2",
                "strobe 16",
                "t0 through 12288",
                key,
                value,
                {"gains": gains, "minimum": powers, "slip": slip},
                grade="paired reduction",
            )
    response = read("source_response")
    beat = read("bound_beat")
    if response and beat:
        from .clock_veto import beat_controls, growing_mode_veto

        for p in response["results"]:
            verdict = growing_mode_veto(
                p, rule="new128 negative", period=8, observable="source power center"
            )
            require(verdict == "veto center-only recoil", "unstable response")
            add(
                "source_response",
                "new128 negative",
                str((p["n"], p["eps"])),
                "source power center",
                "6400 to 10880",
                "passes growing mode screen",
                False,
                {"verdict": verdict, "error": p["fractional_change_error"]},
                grade="paired reduction",
            )
        for q in beat["rows"]:
            if q["fit"] is None:
                require(max(map(max, q["diff"])) < 1e-11, "class")
                continue
            bands = beat_controls(q)
            require(
                max(bands[:2]) < 0.001
                and bands[2] > 2
                and max(abs(x[4]) for row in q["logs"] for x in row["data"]) < 1e-7,
                "localized beat",
            )
            add(
                "bound_beat",
                "new128 negative",
                str((q["i"], q["e"])),
                "centroid half difference",
                "A1 through A1025",
                "beat amplitude exceeds 2 with small net export",
                True,
                bands,
                grade="paired reduction",
            )
    recoil = read("recoil_budget")
    if recoil:
        for case in recoil["results"]:
            end = case["rows"][-1]
            require(
                end["t"] == 10880
                and end["gap"][1] < 0.002
                and end["gap"][0] > 0.13
                and end["quiet"][0] < 0.001
                and abs(end["interior"] + end["cross"])
                < 0.002 * abs(end["probe_delta"]),
                "late partition",
            )
            add(
                "recoil_budget",
                "new128 reduced",
                "slow odd incidence " + str(case["e"]),
                "free velocity bound",
                "t10880",
                "exterior source power past 48 suffices for probe deficit",
                0.6 * end["absolute_outside48"] >= abs(end["probe_delta"]),
                end,
                grade="paired reduction",
            )
    projected = read("gap_projection")
    remote = read("gap_remote")
    if projected and remote:
        require(projected["csr"] == remote["csr"], "projection rule")
        samples = {
            r["name"]: r["trace"] for r in projected["rows"] if r["eps"] >= 0.004
        }
        for key in ("plus", "minus"):
            trace = samples[key]
            require(
                0.35 < trace[0]["seed"] < 0.38
                and abs(trace[-1]["fraction"] - trace[0]["seed"]) < 3e-6,
                "seeded overlap",
            )
            add(
                "gap_projection",
                "new128 negative",
                key,
                "unloaded odd projection",
                "A1",
                "paths launch below 1 percent overlap",
                False,
                trace[0],
            )
        far = remote["rows"][0]["trace"]
        require(
            far[0]["seed"] < 1e-20
            and far[-1]["excess_amp"] > 1e-12
            and far[-1]["fraction"] < 1e-12,
            "small projection",
        )
        add(
            "gap_remote",
            "new128 negative",
            "remote writer",
            "unloaded odd projection",
            "A361",
            "local power lies mostly in gap modes",
            far[-1]["bound_inside"] > 0.5 * far[-1]["inside"],
            far[-1],
        )
    survival = read("gap_survival")
    modes = read("gap_floquet")
    if survival and modes:
        from .pin_filter import WIDE_PIN, certificate, wide_certificate

        certificate()
        hashes["powerchart"] = WIDE_PIN
        add(
            "powerchart",
            "new128 negative line",
            "paired localized exact comparison box",
            "occupied derivative",
            "16 ticks",
            "linear stability",
            False,
            wide_certificate(),
            grade="conditional theory certificate",
        )
        panel = [q for q in modes["rows"] if not q["quiet"]]
        require(
            len(panel) == 6
            and all(len(q["modes"]) == 2 and q["nearest"] > 0.14 for q in panel),
            "finite spectrum",
        )
        add(
            "gap_floquet",
            "new128 linear odd",
            "padded parity blocks",
            "gap angles",
            "A1 to A9",
            "gap empty",
            False,
            panel,
        )
        for label in ("writer", "reader"):
            series = [q for q in survival["rows"] if q["label"] == label]
            require(
                [q["r"] for q in series] == [4, 8, 16, 24, 32, 48]
                and all(q["error"] < 1e-9 for q in series),
                "nested budgets",
            )
            add(
                "gap_survival",
                "product23 negative",
                label,
                "class power",
                "through t361",
                "net export above .99 from peak inside radius 16",
                series[2]["export"] > 0.99,
                series,
            )
    delayed = read("gap_reader")
    clean = read("gap_readback")
    if delayed and clean:
        d = delayed["rows"]
        c = clean["rows"]
        require(
            delayed["csr"] == clean["csr"]
            and delayed["cut"] == 169
            and max(d["L"]["tail"]) < 5e-6
            and d["Lerase"]["loss"][-1][0] < 1e-10
            and d["Lwriter"]["data"][-1][0] < 1e-10
            and max(d[k]["sign"][0] for k in ("-L", "-R")) < 1e-10,
            "reader controls",
        )
        require(
            c["Lboth"][0][0] < 1e-11
            and c["Rboth"][0][0] < 1e-11
            and c["LR"][-1][0] > 1e-8,
            "fresh reader",
        )
        add(
            "gap_readback",
            "product23 negative",
            "central transplant",
            "reader waveform",
            "t361",
            "L and R agree within 1e-8 after writer deletion",
            False,
            c["LR"][-1],
        )
        for label in ("L", "R"):
            pre = max(v[0] for v in d[label]["data"][:169])
            add(
                "gap_reader",
                "product23 negative",
                label + " writer",
                "reader waveform",
                "through t169",
                "early change below 1e-10",
                pre < 1e-10,
                {"peak": pre},
            )
    dual = read("gap_dual")
    probe = read("gap_probe")
    if dual and probe:
        same, other = [dual["rows"][k] for k in ("same", "other")]
        require(
            dual["csr"] == probe["csr"]
            and probe["baseline"] < 1e-12
            and same["series"][-1][4] > 0.003
            and max(other["peak"]) < 1e-5,
            "relative sign controls",
        )
        key = "relative sign leaves source power within 1e-12"
        for prep, q in (("same parity", same), ("opposite parity", other)):
            add(
                "gap_dual",
                "product23 negative",
                prep,
                "source site power",
                "t1..321",
                key,
                q["peak"][4] * dual["eps"] ** 2 < 1e-12,
                {"peak": q["peak"], "end": q["series"][-1], "eps": dual["eps"]},
            )
        rows = probe["rows"]
        for i in (0, 8):
            excess = [
                rows[i + 4 + k]["far"][1][1] - rows[i + k]["far"][1][1]
                for k in range(4)
            ]
            require(all(1.9e-7 < x < 2e-7 for x in excess), "matched left")
            add(
                "gap_probe",
                "product23 negative",
                f"new128 quarter carrier phase {i // 8}",
                "x below -24",
                "t321",
                "left fraction unchanged by clock",
                False,
                excess,
            )
    velocity = read("velocity_checks")
    if velocity:
        sample = [
            r
            for r in velocity["logs"]
            if r["label"] in ("distributed", "complex", "point", "tail")
        ]
        require(
            len(sample) == 32
            and all(
                r[k]["defect"] >= r[k]["floor"] > 0
                for r in sample
                for k in ("operator", "HS")
            ),
            "velocity floor",
        )
        ends = [s["rows"][-1] for s in velocity["scales"]]
        require(
            len(ends) == 2 and all(0 < r["floor"] <= r["defect"] < 1e-6 for r in ends),
            "wide reflection",
        )
        add(
            "velocity_checks",
            "free scattering",
            "point, distributed and controlled tails",
            "both norms",
            "common time",
            "sample satisfies velocity floor",
            True,
            sample,
            grade="reduced matrices",
        )
        add(
            "velocity_checks",
            "free scattering",
            "norm two reflections",
            "operator",
            "common time",
            "defect at least 1e-6 independent of width",
            False,
            ends,
            grade="reduced matrices",
        )
    null = read("null_review")
    if null:
        exact = null["exact"]
        outcomes = null["observed"]
        require(
            exact["delta"][:2] == ["0", "0"]
            and all(
                q["error"] < 3e-12 and abs(q["jump"][0]) < 1e-11
                for q in outcomes.values()
            )
            and outcomes["direct"]["jump"][1] > 3.7e-8
            and outcomes["reverse"]["jump"][1] < -3.7e-8,
            "from rest",
        )
        add(
            "null_review",
            "product23 negative",
            "zero incoming free drift in both classes",
            "free continuation",
            "single flash",
            "zero velocity and momentum remain zero",
            False,
            null,
            grade="rational free forms plus native replay",
        )
    drift = read("flash_drift")
    if drift:
        target = drift["predicted"]
        require(1.79e-8 < target < 1.81e-8, "predicted drift")
        pairs = drift["rows"]
        observed = []
        for sign, side in ((1, "direct"), (-1, "reverse")):
            active, cut = [pairs[q][side] for q in ("base", "turn")]
            require(
                active["events"] == cut["events"]
                and len(active["events"]) == 1
                and active["events"][0][:2] == [1, 1]
                and min(active["guard"], cut["guard"]) > 0,
                "matched flash",
            )
            offsets = [
                a[1] - b[1] for a, b in zip(active["logs"], cut["logs"], strict=True)
            ]
            require(
                abs(offsets[0]) < 1e-14
                and max(abs(q - sign * target) for q in offsets[1:]) < 1e-12,
                "velocity",
            )
            observed.append(offsets)
        add(
            "flash_drift",
            "product23 negative",
            "single flash",
            "postflash free velocity",
            "2..512",
            "switching off angle preserves drift",
            False,
            observed,
        )
    cold = read("cold_review")
    spin = read("cold_spin")
    if cold and spin:
        cases = {(q["mode"], q["id"]): q for q in cold["observations"]}
        aligned = cases["negative", 51]
        multi = cases["negative", 115]
        local = {q["id"]: q for q in spin["rows"]}
        require(
            cold["unique"] == 90
            and aligned["minimum"][2] > 0.86
            and max(cases[c, 51]["last"][2] for c in ("positive", "free")) < 0.25
            and local[51]["range"][0] > 0
            and local[114]["range"][0] > 0,
            "cold controls",
        )
        add(
            "cold_spin",
            "product23 negative",
            "four cold sites",
            "A every two ticks",
            "192..352",
            "circulation requires loading the gap profile",
            False,
            local[51],
        )
        require(multi["minimum"][2] > multi["timing_cap"], "class split")
        add(
            "cold_review",
            "product23 negative",
            "two-bank cold start",
            "best 17-site fraction",
            "192..352",
            "all concentrated power fits one timing parity",
            False,
            multi,
        )
    exterior = read("gap_review")
    if exterior:
        require(
            exterior["tick_one"][0] > 0.00028 > exterior["tick_one"][1]
            and exterior["errors"]["reconstruct"] < 1e-9
            and exterior["direction"]["unsigned"] < 8,
            "exterior controls",
        )
        for model, err in exterior["errors"].items():
            add(
                "gap_review",
                "product23 negative",
                model,
                "radius 64 export",
                "240 ticks",
                "boundary model predicts magnitudes within 1e-9",
                err < 1e-9,
                err,
            )
            add(
                "gap_review",
                "product23 negative",
                model,
                "radius 64 export",
                "240 ticks",
                "boundary model identifies heavier side",
                exterior["direction"][model] == 8,
                exterior["direction"][model],
            )
        add(
            "gap_review",
            "product23 negative",
            "superseded candidate64",
            "full rails",
            "tick 1",
            "prepared recurrence",
            False,
            exterior["tick_one"][0],
        )
    blind_gap = read("gap_blind")
    if blind_gap:
        require(
            len(blind_gap["rows"]) == 8
            and max(r["max_error"] for r in blind_gap["rows"]) < 1e-9,
            "gap holdout",
        )
        add(
            "gap_blind",
            "product23 negative",
            "eight reserved smooth phases",
            "six cuts and best window",
            "240 ticks",
            "full recurrence forecast within 1e-9",
            True,
            [r["max_error"] for r in blind_gap["rows"]],
        )
    from .front_return import PIN as fast_pin
    from .front_return import candidate, controls, recurrence

    hashes["fastline"] = fast_pin
    stencil = controls()
    for q, kind in ((5, "power"), (5, "minus"), (5, "plus"), (6, "plus")):
        for history in ("exact movie", "vanishing error on expanding windows"):
            verdict = recurrence(
                q=q,
                shift=2 - q,
                kind=kind,
                history=history,
                bounded_line=True,
                positive_coins=True,
                free_ahead=True,
                retained=True,
                uniform_limit_guards=True,
            )
            add(
                "fastline",
                "positive coins free ahead",
                "bounded line with retained stock",
                f"{q}/{kind}",
                history,
                "relative return possible",
                verdict != "excluded",
                stencil,
                grade="conditional line theorem",
            )
    replay = read("front_return")
    if replay:
        # Retrospective example only. No universal waveform tolerance or stock floor.
        first, last = [
            next(r["ray"] for r in replay["rows"] if r["m"] == t) for t in (200, 4090)
        ]
        floor = first["mass"] / 2
        verdict = candidate(last, wave_tol=0.002, min_stock=floor)
        add(
            "front_return",
            "alternating pairs",
            "predicted ray",
            "17 sites",
            "4090 to 4095 walks",
            "wave and half initial window stock",
            verdict == "finite candidate",
            {
                "verdict": verdict,
                "floor": floor,
                "reference_walk": 200,
                "wave_tol": 0.002,
                "window": last,
                "native_check": "left best17 center and fraction at walks 100-216 only",
            },
            grade="paired reduction",
        )
    release = read("gap_release")
    tracks = read("gap_tracks")
    if release and tracks:
        modes = release["rows"]
        opened = modes["alternating_pairs"]["log"][-1]
        require(
            max(q["error"] for q in modes.values()) < 1e-11
            and sum(opened["flux"][2]) > 0.99
            and abs(sum(modes["both_alt"]["log"][-1]["flux"][2])) < 1e-12
            and tracks["mirror_error"] < 1e-11,
            "phase release",
        )
        add(
            "gap_release",
            "product23 negative",
            "identical initial site powers and field",
            "normalized outward power",
            "240 ticks",
            "power and field determine escape",
            False,
            opened,
        )
    gap = read("gap_corrected")
    cycle = read("gap_check")
    phases = read("gap_phase")
    if gap and cycle and phases:
        runs = {(q["n"], q["kind"]): q for q in gap["logs"]}
        base = runs[128, "base"]
        require(
            base["t"] == 4096
            and base["maxerr"] < 1e-10
            and max(cycle["ticks"]) < 1e-13
            and base["minrail"] > 0.026,
            "prepared period",
        )
        wide = runs[512, "base"]
        require(
            wide["least"] > 0.999
            and max(runs[512, k]["log"][-1][3] for k in ("emit", "turn", "positive"))
            < 0.4
            and phases["csr"] == gap["rules"]["512/base"],
            "binding controls",
        )
        add(
            "gap_corrected",
            "product23 negative",
            "prepared new128",
            "full rails",
            "4096 ticks",
            "finite localized recurrence",
            True,
            base["log"][-1],
        )
        add(
            "gap_phase",
            "product23 negative",
            "same initial powers",
            "radius eight",
            "208 ticks",
            "initial power fixes retention",
            False,
            [q["log"][-1] for q in phases["logs"]],
        )
        add(
            "gap_corrected",
            "product23 negative",
            "perturbed launch",
            "full rails",
            "4096 ticks",
            "localization implies phase locking",
            False,
            runs[128, "scale0.99"]["maxerr"],
        )
    trap = read("trap_checks")
    if trap:
        require(
            all(
                trap[k]["observed"]["status"] == "reject"
                for k in ("focus", "matched", "plus", "minus")
            )
            and all(trap[k]["status"] == "missing" for k in ("broken", "seam")),
            "return controls",
        )
        add(
            "trap_checks",
            "carry12",
            "free calibrated focus",
            "paired currents",
            "48 ticks",
            "equal widths establish translated return",
            False,
            trap["focus"],
        )
    focus = read("carry_focus")
    if focus:
        require(
            focus["rows"][24][11] > 0.99999
            and focus["matched"][24][14] < 0.27
            and max(focus["errors"]) < 1e-10,
            "free focus",
        )
        add(
            "carry_focus",
            "carry12",
            "inverse impulse and rotated control",
            "initial site power and global N E P",
            "24 ticks",
            "matched power and totals fix focus",
            False,
            [focus[k][24] for k in ("rows", "matched")],
        )
    coherence = read("carry_blind")
    if coherence:
        cases = coherence["rows"]
        require(
            len(cases) == 10
            and all(
                all(case["tests"].values()) and max(case["errors"]) < 1e-13
                for case in cases
            ),
            "blind phase",
        )
        add(
            "carry_blind",
            "carry12",
            "free calibrated two-packet sector",
            "pointwise initial N E P",
            "ten frozen horizons",
            "initial local densities determine outgoing regional currents",
            False,
            [case["right"] for case in cases],
            grade="exact free totals plus native flux",
        )
    charge = read("fabric_charge")
    joint = read("fabric_joint")
    tail = read("fabric_tail")
    launch = read("fabric_launch")
    guided = read("guide")
    if charge and joint and tail and launch and guided:
        require(
            charge["blocks"] == [132] * 16 and len(charge["patterns"]) == 33, "density"
        )
        add(
            "fabric_charge",
            "fabric4",
            "ordinary sign shell",
            "period eight rectangular densities",
            "one generation",
            "nonzero conserved local total",
            False,
            charge["blocks"],
            grade="integer rank",
        )
        require(
            charge["mixed"][:20] == [0] * 20
            and charge["mixed"][20] == 2
            and len(joint["merged"]) == 6
            and max(joint["merged"]) < 1e-12,
            "joint",
        )
        add(
            "fabric_joint",
            "fabric4",
            "uniform g70 patch",
            "X0",
            "g70 through g90",
            "tip and debris effects add",
            False,
            joint["patch"][-1],
        )
        require(
            len(launch["jets"]) == 4
            and max(launch["packets"]) < 1e-13
            and len(tail["facts"]) == 13
            and max(max(q[1:]) for q in tail["facts"]) < 1e-13,
            "factual",
        )
        add(
            "fabric_tail",
            "fabric4",
            "four emitted squares",
            "X0 tolerance 1e-13",
            "109..121",
            "square removal localized",
            True,
            tail["facts"][-1],
        )
        near = tail["controls"][1]
        require(
            not any(q[1] for q in near)
            and near[1][2] > 1e-4
            and tail["controls"][2][2][1] > 0,
            "hidden",
        )
        add(
            "fabric_tail",
            "fabric4",
            "one dimmed square",
            "X0 tolerance 1e-13",
            "0..12",
            "sign movie fixes physical state",
            False,
            near[1],
        )
        require(guided["alone"]["guide"] > 0 and not guided["verified"], "guide")
        add(
            "guide",
            "fabric4",
            "104 separate g70 probes",
            "ten-step guide test",
            "70..128",
            "guided counterfactual implies direct occurrence",
            False,
            guided["alone"],
            grade="sign quotient",
        )
    blind = read("fabric_blind")
    if blind:
        trials = blind["rows"]
        require(
            len(trials) == 48 and any(q["first"] is not None for q in trials), "holdout"
        )
        add(
            "fabric_blind",
            "fabric4",
            "reserved 24 paired amplitudes",
            "sign",
            "0..24",
            "isolated XOR sufficient",
            False,
            [q["id"] for q in trials if not q["noisy"] and q["first"] is not None],
        )
        add(
            "fabric_blind",
            "fabric4",
            "reserved 24 paired amplitudes",
            "sign",
            "0..24",
            "frozen quotient predicts all frames",
            not any(q["misses"] for q in trials),
            [q["id"] for q in trials if q["misses"]],
        )
    passive = read("passive")
    if passive:
        from fractions import Fraction

        points = passive["rows"]
        changes = [Fraction(pt["delta"]["turn"]) for pt in points]
        require(
            changes[0] > changes[1] > 0 > changes[2]
            and not any(changes[3:])
            and all(pt["events"] == points[0]["events"] for pt in points[:4])
            and all(Fraction(value) > 0 for value in points[1]["delta"].values()),
            "point response",
        )
        add(
            "passive",
            "product23",
            "isolated center response at fixed spectators",
            "free E",
            "one A return",
            "nonnegative outgoing radiation alone can balance every point response",
            False,
            points[1],
            grade="exact reduced jump and finite native field",
        )
    rank = read("flash_rank")
    if rank:
        rows = rank["rows"]
        require(
            len(rows) == 5
            and all(z["events"] == rows[0]["events"] and z["det"] != "0" for z in rows)
            and rows[1]["delta"][:2] == rows[4]["delta"][:2]
            and rows[1]["delta"][2] != rows[4]["delta"][2],
            "fixed input split",
        )
        add(
            "flash_rank",
            "product23",
            "matched incoming N E P and field through tick 64",
            "postflash free current",
            "2",
            "incoming totals and field determine outgoing momentum",
            False,
            [rows[1], rows[4]],
            grade="exact reduced jump and finite native field",
        )
    flash = read("flash")
    if flash:
        past = flash.get("backward_free", [])
        if past:
            require(
                len(past) == 4
                and all(
                    len(q["peaks"]) == 250
                    and (max(q["peaks"]) < 0.97 if q["x"] < 0 else q["peaks"][0] > 1)
                    for q in past
                ),
                "free inverse",
            )
            add(
                "flash",
                "product23",
                "normalized free inverse",
                "peak radius",
                "250 reverse steps",
                "positive and negative source x have identical past threshold status",
                False,
                [max(q["peaks"]) for q in past],
            )
        event = flash["active"]["above"]
        require(
            len(event["hit"]) == 1
            and event["hit"][0][:2] == [1, 1]
            and event["bg"][-1] < 1e-13
            and flash["above"]["low"][0] > 1e-11
            and flash["above"]["high"][1] < -4e-11
            and not any(flash["below"]["last"]),
            "single flash",
        )
        add(
            "flash",
            "product23",
            "one site emits at tick 1",
            "normalized free current",
            "even pairs 2 through 500",
            "background recovery restores both free currents",
            False,
            flash["above"],
        )
    same = read("same_class")
    if same:
        direct, *cuts = same["logs"]
        tr = direct["trace"]
        require(
            tr[15]["overlap"] == [8]
            and all(not q["overlap"] for q in tr[:15])
            and max(tr[13]["change"]) < -1.9e-10
            and all(max(q["mixed"] for q in c["trace"][:15]) < 1e-12 for c in cuts),
            "same class control",
        )
        add(
            "same_class",
            "product23",
            "gap 16, normalized 0.18",
            "power",
            "13",
            "distinct transfer classes required for precontact response",
            False,
            tr[11:16],
        )
    timing = read("timing")
    if timing:
        packet = timing["rows"][-1]
        final = packet["trace"][-1]
        require(
            packet["local"] and final[1] < 2e-8 and final[2] > 0.02, "timing control"
        )
        add(
            "timing",
            "product23",
            "alternating homogeneous background",
            "normalized local B packet",
            "65",
            "source angle predicts dark packet to 0.01 in normalized L2",
            False,
            final,
        )
    pilot = read("nextscan")
    return {
        "facts": facts,
        "joint_ledger": ledger_snapshot,
        "missing_files": missing,
        "hashes": hashes,
        "selection": select(pilot) if pilot else [],
    }


def review(inv):
    facts = inv["facts"]

    def check(rule, key, obs="*", prep="*", grade="binary64"):
        return evaluate(Scope(rule, prep, obs, "*", grade), {key: True}, facts)

    checks = {
        "shift": check("103992", "displacement requires continued drift"),
        "bias": check("row19", "seed fixes direction"),
        "headon": check("3210", "every pair escapes"),
        "cross_rule": check("row19", "every pair escapes"),
        "power": check("3210", "power determines response"),
        "missing_incoming": check(
            "row19", "seed fixes direction", prep="established incoming"
        ),
        "odd": check(
            "44176",
            "nonzero odd conserved sum",
            grade="rational rank on supplied reactions",
        ),
        "reservoir": check(
            "44176", "nonzero odd conserved sum", obs="cycle plus reservoir", grade="*"
        ),
        "sign": check("bare19424", "mask", "exact sign histories"),
        "decoder": check("bare19424", "any deterministic decoder can meet tolerance"),
        "free": check("bare19424", "free continuation"),
        "wrong_grade": check("bare19424", "mask", "exact sign histories", grade="real"),
        "wrong_extension": check("E14", "mask", "exact sign histories"),
    }
    checks["phase"] = check("bare19424", "position and six shifts suffice", "survival")
    checks["early"] = check("bare19424", "formation amplitudes cannot affect storage")
    checks["readout"] = check("bare19424", "formation amplitudes cannot affect readout")
    checks["late_record"] = check(
        "bare19424", "formation amplitudes cannot affect readout", prep="late x202"
    )
    checks["calibration"] = check("bare19424", "selection survives both 1e-4 offsets")
    checks["agreement"] = check(
        "bare19424", "isolated mean drift determines both records"
    )
    checks["independent"] = check(
        "bare19424", "other receiver or reader changes local history"
    )
    checks["forever"] = check(
        "bare19424", "other receiver or reader changes local history", grade="real"
    )
    for label, rule, prep in [
        ("free_phase", "carry12", "free calibrated two-packet sector"),
        ("phase_collision", "carry12", "nonlinear collision"),
        ("phase_fabric", "fabric4", "*"),
    ]:
        checks[label] = check(
            rule,
            "initial local densities determine outgoing regional currents",
            prep=prep,
            grade="exact free totals plus native flux",
        )
    for name, prep in (
        ("joint_sign", "same parity"),
        ("class_sign", "opposite parity"),
    ):
        checks[name] = check(
            "product23 negative",
            "relative sign leaves source power within 1e-12",
            prep=prep,
        )
    for name, claim in (
        ("pair_local", "two local powers above two"),
        ("pair_lock", "no full relative slip"),
        ("pair_kick", "both sampled kicks nonamplified"),
    ):
        checks[name] = check("new128 pair", claim, grade="paired reduction")
    checks["pair_stability"] = check(
        "new128 pair", "asymptotically stable", grade="paired reduction"
    )
    for t in (0, 1792, 4096):
        checks[f"partner_{t}"] = check(
            "new128 pair",
            "both endpoint gains exceed intact",
            prep=f"remove at {t} cut10",
            grade="paired reduction",
        )
    checks["tangent_expansion"] = check(
        "new128 pair", "sampled subspace nonexpanding", grade="restricted tangent"
    )
    checks["tangent_scope"] = check(
        "new128 pair", "sampled subspace nonexpanding", grade="full tangent"
    )
    for stamp in ("1792", "6144"):
        checks["graft_" + stamp] = check(
            "new128 graft",
            "paired signal raises peak gain",
            prep=stamp,
            grade="diagnostic graft",
        )
    checks["graft_scope"] = check(
        "new128 pair", "paired signal raises peak gain", grade="paired reduction"
    )
    for key, law in (
        ("clock", "negative product23 clock"),
        ("free", "free paired walk"),
    ):
        checks["affine_" + key] = check(
            law, "interpolation within 1.25 sites", grade="finite replay"
        )
    checks["relative_link"] = check(
        "relative paired link",
        "nonidentity relative map allowed",
        grade="conditional deduction",
    )
    for name, key in (
        ("fast_drive", "fast retains sign"),
        ("slow_drive", "early slow zero persists"),
    ):
        checks[name] = check(
            "new128 negative weak dark probes", key, grade="conditional nonzero ray"
        )
    for i, movie in enumerate(("h each tick", "normalized A power even ticks")):
        checks["local_exit_" + str(i)] = check(
            "nominal new128 infinite line",
            "unshifted repetition",
            obs=movie,
            grade="conditional occupied forced cone",
        )
    checks["joint_79"] = check(
        "nominal synchronized negative23 line",
        "simultaneous positive stocks at opposite 7/9",
        grade="conditional moving ramps",
    )
    checks["separate_79"] = check(
        "nominal synchronized negative23 line",
        "separate positive limsups at opposite 7/9",
        grade="conditional moving ramps",
    )
    for name, obs in (
        ("quantile", "interior quantile derivative"),
        ("snapshot_speed", "snapshot j/n"),
    ):
        checks[name] = check(
            "nominal synchronized negative23 line",
            "speed 2/3 with atom at most 171/500",
            obs=obs,
            grade="conditional local transport bound",
        )
    for label, key, extra in (
        ("slow_mean", "nonvanishing dyadic mean square residual", ""),
        ("slow_strong", "failure of strong scattering", " and combined norm limit"),
        ("slow_missing_norm", "failure of strong scattering", ""),
    ):
        checks[label] = check(
            "negative23 infinite line",
            key,
            prep="permanently free fixed exteriors, bounded norm, signed U(N)=O(sqrt N) per side"
            + extra,
            grade="conditional free exterior",
        )
    from .edge_filter import PREP

    for label, extra in (
        ("anti_strong", " and combined norm limit"),
        ("anti_missing_norm", ""),
    ):
        checks[label] = check(
            "negative23 infinite line",
            "failure of strong scattering",
            prep=PREP + extra,
            grade="conditional band edge filter",
        )
    from .edge_filter import POWER_OBS, POWER_PREP

    for label, obs, prep in (
        ("edgepower", POWER_OBS, POWER_PREP),
        ("edgepower_total", "whole-site power", POWER_PREP),
        ("edgepower_finite", POWER_OBS, "finite clock resemblance"),
        ("edgepower_external", POWER_OBS, "prescribed external free-cut drive"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "positive zero-speed remainder",
            prep=prep,
            obs=obs,
            grade="conditional unsigned accounting",
        )
    from .edge_matrix import FIELD_OBS, FIELD_PREP

    for label, obs, prep in (
        ("edgefield", FIELD_OBS, FIELD_PREP),
        ("edgefield_probe", "even probe fields", FIELD_PREP),
        ("edgefield_finite", FIELD_OBS, "finite near-return"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "positive zero-speed remainder",
            prep=prep,
            obs=obs,
            grade="conditional field accounting",
        )
    for label, obs in (
        (
            "couplededge",
            "maximum A radius, field and normalized A component deviation on |j|<=25, both timings",
        ),
        ("couplededge_partial", "occupied A only"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "positive zero-speed remainder",
            prep="weak B22, local registered comparison-box return, cumulative d(t)^4 O(sqrt T)",
            obs=obs,
            grade="conditional coupled accounting",
        )
    from . import beat_channels

    for name, line, obs in (
        ("beat_open", "sum", beat_channels.OBS),
        ("beat_closed", "difference", beat_channels.OBS),
        ("beat_unprojected", "sum", "finite launch transient"),
        ("beat_emitted", "sum", "nonzero emitted amplitude"),
    ):
        checks[name] = check(
            "nominal synchronized negative23 line",
            f"parity 0 {line}",
            prep=beat_channels.PREP,
            obs=obs,
            grade=beat_channels.GRADE,
        )
    for name, obs in (
        ("beat_forced", "forced quadratic sum response"),
        ("beat_native", "native late-time radiation"),
    ):
        checks[name] = check(
            "nominal synchronized negative23 line",
            "parity 0 uniformly bounded total l2",
            obs=obs,
            grade="conditional forced spectrum",
        )
    for label, key in (
        ("beat_interval", "all within stationary intervals"),
        ("beat_ten", "all within ten percent"),
        ("beat_nulls", "global and mixed sign nulls"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            key,
            grade="binary64 active reduction with native spot checks",
        )
    for label, obs, prep in (
        ("fast_fourth", beat_channels.FAST_OBS, beat_channels.FAST_PREP),
        ("fast_finite", "finite native trajectory", beat_channels.FAST_PREP),
        ("fast_irregular", beat_channels.FAST_OBS, "arbitrary localized branch"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "fast parity 0 localized continuation",
            obs=obs,
            prep=prep,
            grade="conditional fourth harmonic",
        )
    from . import mode_chart

    for label, obs, prep in (
        ("chart_tangent", mode_chart.OBS, mode_chart.PREP),
        ("chart_c1", mode_chart.OBS, "localized C1 invariant manifold"),
        ("chart_transient", "finite trajectory", mode_chart.PREP),
        ("chart_curved", "higher-order probe projection", mode_chart.PREP),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "tangent can carry probe",
            obs=obs,
            prep=prep,
            grade=mode_chart.GRADE,
        )
    for label, obs in (
        ("chart_cost", mode_chart.COST_OBS),
        ("chart_box", "one finite box"),
    ):
        checks[label] = check(
            "nominal synchronized negative23 line",
            "delta times sqrt(1 + wave support radius) tends to zero",
            prep=mode_chart.COST_PREP,
            obs=obs,
            grade="conditional asymptotic cost",
        )
    from . import retention_window

    checks.update(retention_window.review(check))
    from . import entry_cost, lasting, paired_write, sender, write_balance

    checks.update(write_balance.review(check))
    checks.update(entry_cost.review(check))
    checks.update(sender.review(check))
    checks.update(paired_write.review(check))
    checks.update(lasting.review(check))
    from . import (
        branch_scope,
        clock_scope,
        collective,
        comb_check,
        field_scope,
        ground_packet,
        linear_scope,
        local_front,
        pair_evidence,
        phase_count,
        sign_scope,
        translation_check,
    )

    checks.update(phase_count.review(check))
    checks.update(ground_packet.review(check))
    checks.update(local_front.review(check))
    checks.update(pair_evidence.review(check))
    checks.update(collective.review(check))
    checks.update(sign_scope.review(check))
    checks.update(branch_scope.review(check))
    checks.update(clock_scope.review(check))
    checks.update(field_scope.review(check))
    checks.update(linear_scope.review(check))
    checks.update(translation_check.review(check))
    checks.update(comb_check.review(check))
    checks["chart_holder"] = check(
        "nominal synchronized negative23 line",
        "slow tangent projection possible",
        prep="localized invariant C^1,alpha chart, ambient alpha > 2/3",
        obs=mode_chart.OBS,
        grade="conditional Holder obstruction",
    )
    checks["atomless_fast"] = check(
        "nominal synchronized negative23 line",
        "atomless support point",
        grade="conditional weak limit",
    )
    checks["atom_subsequence"] = check(
        "nominal synchronized negative23 line",
        "atomless support point",
        grade="subsequence",
    )
    checks["strip_bound"] = check(
        "nominal synchronized negative23 line",
        "positive outward limsup above max(sigma,D)",
        obs="side stock 327/1000",
        grade="conditional total stock",
    )
    checks["strip_sample"] = check(
        "nominal synchronized negative23 line",
        "positive outward limsup above max(sigma,D)",
        grade="finite sample",
    )
    checks["speed_cap"] = check(
        "phase0 negative23 synchronized line",
        "positive occupied power strictly beyond max(sigma,d)",
        obs="17/20",
        grade="conditional tilted walk",
    )
    checks["q5_power"] = check(
        "positive coins free ahead",
        "relative return possible",
        obs="5/power",
        grade="conditional line theorem",
    )
    checks["q6_minus"] = check(
        "positive coins free ahead",
        "relative return possible",
        obs="6/minus",
        grade="conditional line theorem",
    )
    checks["fading_ray"] = check(
        "alternating pairs",
        "wave and half initial window stock",
        grade="paired reduction",
    )
    checks["stock_single"] = check(
        "phase0 negative23 synchronized line",
        "localized products exhaust occupied stock",
        obs="one limiting velocity",
        grade="conditional moving source",
    )
    checks["stock_window"] = check(
        "phase0 negative23 synchronized line",
        "localized products exhaust occupied stock",
        grade="finite window",
    )
    checks["registered_escape"] = check(
        "nominal new128 infinite line",
        "indefinite confinement",
        grade="conditional occupied forced cone",
    )
    checks["escape_fate"] = check(
        "nominal new128 infinite line",
        "destruction",
        grade="conditional occupied forced cone",
    )
    checks["drive_finite"] = check(
        "new128 negative weak dark probes",
        "fast retains sign",
        grade="finite amplitude",
    )
    checks["remote_unresolved"] = check(
        "new128 remote derivative",
        "native error below second singular value",
        grade="finite numerical",
    )
    checks["remote_dual"] = check(
        "new128 remote derivative",
        "two directions separated across ring sizes",
        grade="finite numerical",
    )
    checks["stable_box"] = check(
        "new128 negative line",
        "linear stability",
        grade="conditional theory certificate",
    )
    checks["all_masks"] = check(
        "negative product23 active A",
        "all masks eligible",
        grade="exact conditional census",
    )
    for label in ("clock", "phase"):
        checks["launch_" + label] = check(
            "negative product23 active A",
            "launch permits anti-return",
            prep=label,
            obs="t0 only",
            grade="conditional wedge and empty odd A",
        )
    for label, mode in (("clock", "exact"), ("phase", "observed"), ("phase", "exact")):
        checks["turn_" + label + "_" + mode] = check(
            "negative product23 active A",
            "peak permits return defect",
            prep=label,
            obs=mode,
            grade="necessary only",
        )
    for label, prep in (
        ("first_empty", "empty exterior"),
        ("first_cancel", "prior traffic"),
    ):
        checks[label] = check(
            "negative product23 link",
            "measurable return",
            prep=prep,
            grade="finite replay",
        )
    checks["first_escape"] = check(
        "negative product23 link", "sustained export", grade="finite replay"
    )
    for n in ("8", "9"):
        checks["radius_" + n] = check(
            "negative product23 periodic",
            "two inputs distinguished",
            prep=n,
            grade="exact native",
        )
    checks["radius_center"] = check(
        "negative product23 compact patch",
        "center alone distinguishes",
        grade="exact first step and finite cone",
    )
    checks["filtered_pair"] = check(
        "paired flash negative23",
        "both filtered energies unchanged",
        grade="finite replay",
    )
    checks["selected_scalar"] = check(
        "free scalar finite Laurent",
        "independent scalar survives",
        grade="conditional deduction",
    )
    checks["paired_refire"] = check(
        "paired flash negative23", "no later flash", prep="4", grade="finite replay"
    )
    checks["paired_factor"] = check(
        "paired flash negative23", "original coefficient -2", grade="kernel and native"
    )
    checks["positive_intercept"] = check(
        "negative product23 one flash",
        "zero intercept contrast",
        grade="conditional deduction",
    )
    checks["matched_offset"] = check(
        "negative product23 single flash",
        "equal invariants imply equal centers",
        grade="finite replay",
    )
    checks["compact_drift"] = check(
        "negative product23 compact words",
        "totals determine free drift",
        grade="rational stencil",
    )
    checks["balanced_summary"] = check(
        "negative product23 ring24",
        "summaries determine reader",
        grade="native diagnostic",
    )
    checks["balanced_swap"] = check(
        "negative product23 ring24",
        "exchange readers and preserve writers",
        grade="native diagnostic",
    )
    checks["sign_port"] = check(
        "negative product23 sign port",
        "frozen sign and current transfer",
        grade="frozen forecast",
    )
    for side in ("reader", "writer"):
        checks["sign_" + side] = check(
            "negative product23 sign port",
            "unchanged by h7 restoration",
            obs=side,
            grade="native diagnostic",
        )
    checks["latent_power"] = check(
        "negative product23 one flash",
        "earlier equal power forces zero mixed current change",
        grade="conditional rational walk",
    )
    for mode in ("base", "turn", "emit"):
        for quantity in "EP":
            checks["joint_" + mode + quantity] = check(
                "negative product23 simultaneous",
                quantity + " has zero mixed contrast",
                prep=mode,
                grade="native diagnostic",
            )
    for target in ("E", "P"):
        checks["charge_" + target] = check(
            "negative product23 quiet with translated flash tests",
            "homogeneous totals determine " + target,
            grade="conditional exact packet",
        )
    checks["charge_wrong_scope"] = check(
        "free paired walk",
        "homogeneous totals determine E",
        grade="conditional exact packet",
    )
    checks["grain_budget"] = check(
        "rational blocks",
        "compatible with R+epsilon <=17.665",
        grade="interval consequence",
    )
    checks["relocated"] = check(
        "negative product23 clock",
        "export lacks persistent sampled concentration",
        grade="finite replay",
    )
    checks["strict_rank"] = check(
        "free paired walk", "first at 4r+3", grade="integer elimination"
    )
    for mode in ("base", "turn", "emit"):
        checks["body_" + mode] = check(
            "negative product23 clock",
            "match future two-sided export",
            prep=mode,
            grade="early forecast" if mode == "base" else "feedback diagnostic",
        )
    for scope in ("blind", "development"):
        for kind in ("full", "fixed_r", "zero_h"):
            checks[f"active_{scope}_{kind}"] = check(
                "negative product23 active exterior",
                "recover all with " + kind,
                prep=scope,
                grade="frozen forecast" if kind == "full" else "retrospective ablation",
            )
    for scope in ("quiet", "dark", "invalid"):
        checks["port_" + scope] = check(
            "negative product23 exterior",
            "two ports recover all held readings",
            prep=scope,
            grade="frozen forecast",
        )
    checks["phase_rank"] = check(
        "new128 graft", "four columns always read", grade="frozen forecast"
    )
    checks["phase_accuracy"] = check(
        "new128 graft", "issued estimates pass both bounds", grade="frozen forecast"
    )
    checks["site_movie"] = check(
        "new128 graft", "center sign preserves movie", grade="native diagnostic"
    )
    checks["angle_alone"] = check(
        "new128 graft",
        "orientation alone preserves high gain",
        grade="diagnostic graft",
    )
    checks["reset_required"] = check(
        "new128 pair", "reset required for peak above 100", grade="paired reduction"
    )
    checks["scalar_score"] = check(
        "new128 pair", "scalar predicts both peak and end", grade="frozen forecast"
    )
    checks["ports"] = check(
        "new128 negative",
        "signed exterior and contrast within frozen tolerance",
        grade="frozen forecast",
    )
    checks["port_scope"] = check(
        "new128 negative",
        "signed exterior and contrast within frozen tolerance",
        obs="unverified exterior",
        grade="frozen forecast",
    )
    checks["mode_veto"] = check(
        "new128 negative", "passes growing mode screen", grade="paired reduction"
    )
    checks["beat"] = check(
        "new128 negative",
        "beat amplitude exceeds 2 with small net export",
        grade="paired reduction",
    )
    checks["recoil_budget"] = check(
        "new128 reduced",
        "exterior source power past 48 suffices for probe deficit",
        grade="paired reduction",
    )
    checks["recoil_scope"] = check(
        "new128 reduced", "exterior source power past 48 suffices for probe deficit"
    )
    checks["path_seed"] = check(
        "new128 negative", "paths launch below 1 percent overlap"
    )
    checks["remote_tail"] = check(
        "new128 negative", "local power lies mostly in gap modes"
    )
    checks["gap_modes"] = check("new128 linear odd", "gap empty")
    checks["class_export"] = check(
        "product23 negative", "net export above .99 from peak inside radius 16"
    )
    checks["reader_clean"] = check(
        "product23 negative",
        "L and R agree within 1e-8 after writer deletion",
        prep="central transplant",
    )
    checks["reader_right"] = check(
        "product23 negative", "early change below 1e-10", prep="R writer"
    )
    checks["reader_left"] = check(
        "product23 negative", "early change below 1e-10", prep="L writer"
    )
    checks["probe_left"] = check(
        "product23 negative", "left fraction unchanged by clock"
    )
    checks["velocity_sample"] = check(
        "free scattering", "sample satisfies velocity floor", grade="reduced matrices"
    )
    checks["velocity_width"] = check(
        "free scattering",
        "defect at least 1e-6 independent of width",
        grade="reduced matrices",
    )
    checks["velocity_scope"] = check(
        "product23 negative",
        "sample satisfies velocity floor",
        grade="reduced matrices",
    )
    checks["null_flash"] = check(
        "product23 negative",
        "zero velocity and momentum remain zero",
        grade="rational free forms plus native replay",
    )
    checks["flash_drift"] = check(
        "product23 negative", "switching off angle preserves drift"
    )
    checks["cold_spin"] = check(
        "product23 negative", "circulation requires loading the gap profile"
    )
    checks["cold_class"] = check(
        "product23 negative", "all concentrated power fits one timing parity"
    )
    checks["unsigned_gap"] = check(
        "product23 negative", "boundary model identifies heavier side", prep="unsigned"
    )
    checks["linear_gap"] = check(
        "product23 negative",
        "boundary model predicts magnitudes within 1e-9",
        prep="linear8",
    )
    checks["phase_escape"] = check(
        "product23 negative", "power and field determine escape"
    )
    checks["gap_phase"] = check("product23 negative", "initial power fixes retention")
    checks["gap_transfer"] = check("carry12", "finite localized recurrence")
    checks["gap_lock"] = check(
        "product23 negative", "localization implies phase locking"
    )
    checks["trapping"] = check("carry12", "equal widths establish translated return")
    checks["trapping_scope"] = check(
        "fabric4", "equal widths establish translated return"
    )
    checks["focus"] = check("carry12", "matched power and totals fix focus")
    checks["density"] = check(
        "fabric4", "nonzero conserved local total", grade="integer rank"
    )
    checks["fabric_carry"] = check(
        "carry12", "nonzero conserved local total", grade="integer rank"
    )
    checks["beyond_shell"] = check(
        "fabric4", "nonzero conserved local total", prep="holes", grade="integer rank"
    )
    checks["tails"] = check("fabric4", "sign movie fixes physical state")
    checks["joint_debris"] = check("fabric4", "tip and debris effects add")
    checks["free_superposition"] = check("fabric4", "isolated XOR sufficient")
    checks["selected"] = check("fabric", "comparison equals M=E", prep="selected ten")
    checks["broader"] = check("fabric", "comparison equals M=E")
    checks["truth"] = check("fabric", "agreement guarantees true past")
    checks["relay"] = check("fabric", "output always copies comparison")
    checks["repeat"] = check("fabric", "same inputs force same table")
    checks["query"] = check("fabric", "output equals Z")
    checks["original"] = check("fabric", "output equals Z", prep="selected P Z")
    checks["vacuum"] = check(
        "3210", "first arrival follows four ticks per site", prep="vacuum X3 .8"
    )
    checks["pulse_limit"] = check("3210", "first arrival follows four ticks per site")
    checks["radius"] = check("3210", "one site bounds all influence")
    checks["unselected"] = check("3210", "sustained unit ray")
    checks["weak_transfer"] = check("3210", "phase and transport factors coincide")
    checks["walk"] = check("weak linear walk", "phase and transport factors coincide")
    checks["budget"] = check(
        "triad", "zero inputs exempt wired terms", grade="compiled incidence"
    )
    checks["exchangeable"] = check(
        "match2", "exchangeable draw preserves every permutation", grade="finite graph"
    )
    checks["contacts"] = check(
        "row1", "weak component gives forward reach", grade="finite graph"
    )
    checks["pruning"] = check("sparse shared WTA", "retains half the graph")
    checks["stars"] = check("source", "retains half the graph")
    checks["word_capacity"] = check(
        "six branches", "word capacity implies sampled survival"
    )
    checks["sector"] = check(
        "angle24", "first tick captures all sector entries", grade="dyadic enclosure"
    )
    checks["comparator"] = check(
        "angle24 plus comparator",
        "single comparator always distinguishes signs",
        grade="rational",
    )
    checks["sensitivity"] = check("angle24", "sector membership preserves bit history")
    checks["different_reader"] = check(
        "angle24", "single comparator always distinguishes signs", grade="rational"
    )
    checks["calibrated"] = check(
        "carry12", "preserves signal norm", prep="calibrated packet", grade="rational"
    )
    checks["background"] = check("carry12", "preserves signal norm", grade="*")
    checks["normalized"] = check(
        "carry12", "reference normalization restores conservation", grade="rational"
    )
    checks["centroid"] = check(
        "carry12", "norm centroid moves at P/E", grade="rational"
    )
    checks["energy"] = check(
        "carry12", "energy centroid moves at P/E", grade="rational"
    )
    checks["reference"] = check(
        "reference21", "homogeneous orbit implies perturbation persistence"
    )
    checks["alternate"] = check(
        "reference21", "turn feedback required for growth", grade="binary64 tangent"
    )
    checks["stripe"] = check("reference21 square7", "field determines wave energy")
    checks["long"] = check(
        "reference21 square7", "alternating damping ensures small response"
    )
    checks["jet"] = check(
        "carry12", "nonzero local wave Hessian extends", grade="exact rank"
    )
    checks["wider"] = check(
        "carry12",
        "nonzero local wave Hessian extends",
        prep="nonlocal",
        grade="exact rank",
    )
    checks["reciprocal"] = check(
        "carry reciprocal 1", "normalized sum unchanged", grade="rational"
    )
    checks["shunt"] = check(
        "carry reciprocal 0", "normalized sum unchanged", grade="rational"
    )
    checks["reciprocal_guard"] = check(
        "carry reciprocal -1", "uniform persistence extends to tested perturbations"
    )
    checks["product"] = check(
        "product8", "feedback changes normalized wave above 1e-10"
    )
    checks["precontact"] = check(
        "product23", "wave overlap required for transport response"
    )
    checks["selection"] = check(
        "product23 sign family", "turning requires g=1", grade="integer census"
    )
    models = {
        g: check("bare19424", g, "80-step sup error <= 1e-9")
        for g in ("mask", "8", "9", "10", "11", "12", "14")
    }
    return {
        "checks": checks,
        "representatives": models,
        "at_least_11_in_list": finite_class(models, {"11", "12", "14"}),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--query", help="JSON containing scope and claims")
    parser.add_argument("--save", action="store_true")
    args = parser.parse_args()
    inv = inventory()
    report = review(inv)
    if args.query:
        q = json.loads(args.query)
        report = evaluate(Scope(**q["scope"]), q["claims"], inv["facts"])
    if args.save:
        write("constraints", {"inventory": inv, "review": report})
    print(
        json.dumps(
            {
                "report": report,
                "missing": inv["missing_files"],
                "selection": inv["selection"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
