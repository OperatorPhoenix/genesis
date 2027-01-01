"""Challenge archived positive translation labels against whole support and symmetry."""

import itertools
import runpy
from collections import Counter
from fractions import Fraction as F

import numpy as np

from ..kernel import PREFIX, ROOT, law
from ..kernel import obs as observations
from .audit import write
from .census import LAB, archive_rows, digest
from .fabric_freeze import pinned
from .screen import OUT
from .stock_filter import require

PIN = "1e668252bf5725ab23eeba42afe3b742b177422a9bb1edefa7782a62409b2ba0"
ROOT_DIR = ROOT / "work/geodesic_correspondence/translationcheck"
LANE = LAB / PREFIX / "experiments/lane2_matter"


def magnitude(x, y):
    a = 4 * (x * x + y * y)
    return a / (F(16, 11) + a) - F(1, 2**20)


def growth():
    x = [F(1, 2)] * 2
    trace = []
    for _ in range(3):
        x = [magnitude(a, b) for a, b in zip([0] + x, x + [0])]
        trace.append([float(q) for q in x])
    require(
        min(x[1:4]) > F(1, 2) and magnitude(F(4, 5), 0) > F(1, 2), "three-tick growth"
    )
    return trace


def replay():
    doc = pinned(ROOT_DIR / "audit.json", PIN)
    for name, h in doc["sources"].items():
        file = (
            LANE
            if name in ("run_lane2_sweep.py", "stencil_library.py")
            else LAB / PREFIX / "harness"
        ) / name
        require(digest(file.read_bytes()) == h, "owner hash")
    lib = runpy.run_path(str(LANE / "stencil_library.py"))
    models = {
        w.law_id: w
        for name, args in (
            ("a_1d_random_sweep", (240,)),
            ("a_1d_structured", ()),
            ("a_2d_candidates", (60,)),
        )
        for w in lib["build_track_" + name](*args)
    }
    models.update({w.law_id: w for w in lib["build_theory_priority_laws"]()})
    runs = [
        q["detail"]
        for q in archive_rows(
            (LAB / PREFIX / "ledger/experiments.jsonl.gz").read_bytes()
        )
        if q["section"] == "Archive runs"
        and q["candidate"] == "lane2_matter"
        and q["detail"]["track"] == "canonical"
        and q["result"] == "translation"
        and q["status"] == "positive"
    ]
    by_wire = Counter(r["csr_hash"] for r in runs)
    selected = [r for r in runs if "chiral" not in r["experiment"].lower()]
    require(
        len(runs) == 40
        and len(selected) == 11
        and all(by_wire[r["csr_hash"]] == 1 for r in selected),
        "translation census",
    )
    results = []
    for run in selected:
        m = run["summary_metrics"]
        w = models[m["law_id"]]
        shape = tuple(map(int, run["substrate"].split("_")[0].split("x")))
        terms = tuple(
            law.StencilTerm(s, n, parents) for s, n, parents in w.species_terms[0]
        )
        spec = law.HomogeneousLatticeSpec(
            shape=shape, terms=terms, config=law.ArcheConfig.canonical(), name=w.law_id
        )
        csr = spec.compile()
        law.ConstraintAuditor.audit(csr, spec=spec, strict=True)
        require(
            csr.csr_sha256 == run["csr_hash"]
            and spec.config.config_hash() == run["config_hash"],
            "wiring",
        )
        active = [term.offsets for term in terms if term.sign]
        zero = (0,) * w.dim
        locked = all(zero in t for t in active)
        bracketed = all(
            zero in t or any(tuple(-x for x in off) in t for off in t) for t in active
        )
        tag = "nested" if locked else "bracketed" if bracketed else "reflected"
        row = {
            "run": run["run_id"],
            "wire": csr.csr_sha256,
            "law": w.law_id,
            "tag": tag,
            "ic": m["ic"],
        }
        results.append(row)
        if m["ic"] == "rand_sparse":
            require(locked, "salted control")
            continue
        if w.dim == 1:
            x = np.zeros(shape)
            x[shape[0] // 2] = 0.8
            live = [t for t in terms if all(v[0] % 4 == 2 for v in t.offsets)]
            require(
                all(
                    t in live or t.sign == 0 or len({v[0] % 4 for v in t.offsets}) > 1
                    for t in terms
                ),
                "off-comb drive",
            )
            require(
                len(live) == 2
                and {t.offsets for t in live} == {((-2,), (-2,)), ((2,), (2,))}
                and all(t.mult == 4 and t.sign == live[0].sign != 0 for t in live),
                "comb reduction",
            )
        else:
            rng = np.random.default_rng(2005 + 31 * shape[0] + 7 * shape[1])
            mask = rng.random(shape) < 0.08
            x = mask * rng.uniform(0.5, 0.88, shape)
            if w.sign_class == "signed":
                x *= rng.choice([-1.0, 1.0], shape)
        step = law.FastCSRStepperF64(csr)
        hist = [x.flatten()]
        for _ in range(m["steps_run"]):
            hist.append(step.step(hist[-1]))
        hist = np.asarray(hist).reshape((-1, *shape))
        on = np.abs(hist) > 0.001
        counts = on.reshape(len(hist), -1).sum(axis=1).tolist()
        track = (
            observations.track_single_structure_1d
            if w.dim == 1
            else observations.track_single_structure_2d
        )
        scores = [
            float(
                np.linalg.norm(
                    track(h, threshold=0.001, periodic=True, channel=None)[
                        "net_displacement"
                    ]
                )
            )
            for h in (hist, hist[len(hist) // 2 :])
        ]
        row.update(
            scores=scores, counts=counts, tail_two=float(abs(hist[-1] - hist[-3]).max())
        )
        if w.dim == 1:
            q = abs(hist)
            defect = 0.0
            for prev, nxt in itertools.pairwise(q):
                a = 4 * (np.roll(prev**2, 2) + np.roll(prev**2, -2))
                defect = max(
                    defect,
                    float(abs(nxt - np.maximum(0, a / (16 / 11 + a) - 2**-20)).max()),
                )
            row.update(
                mirror=float(abs(hist - np.roll(hist[:, ::-1], 1, axis=1)).max()),
                reduction=defect,
                first_full_high=next(
                    i for i, v in enumerate(q) if (v >= 0.5).sum() == 16
                ),
                sign=live[0].sign,
            )
        elif locked:
            require(not (on[1:] & ~on[:-1]).any(), "nested controls")
        require(
            min(abs(v - m["net_displacement"]) for v in scores) < 0.00006,
            "archived score",
        )
    result = {
        "pin": PIN,
        "translation": len(runs),
        "others": results,
        "growth": growth(),
    }
    write("translation_control", result)
    return result


LOCAL = "737ffe051dffb76977eb063f1a88c6ec6535b8af18703f6bcb75d13d9f8ec361"
RULE = "archived canonical lane2 positive translation labels"
GRADE = "archive and deterministic CSR replay"
SPARK = "A5 134 and 179 r2 central .8 spark, 64 periodic sites"


def claims():
    yield (
        "labels",
        "all 40 v1 entries",
        "name census",
        "29 names containing chiral, 11 others each sole positive translation on its wiring",
        "all canonical runs",
    )
    yield (
        "locked",
        "five salted sparse 1D plus three nested 2D laws",
        "exact active term test",
        "zero sites remain zero, no new support",
        "amplitude motion impossible within existing support",
    )
    yield (
        "comb",
        SPARK,
        "threshold .5",
        "all 16 comb sites reach threshold at tick 27, opposite output signs",
        "unrestricted neighboring launch",
    )
    yield (
        "track",
        SPARK,
        "tracker and full wave over 100 ticks",
        "score four coexists with reflection symmetry throughout",
        "rigid localized four-site transport",
    )
    yield (
        "plane",
        "four deterministic sparse 24 by 24 starts",
        "final 30 ticks",
        "each latter-half displacement below .000007",
        "all future motion",
    )


def register(add, hashes):
    control = pinned(OUT / "translation_control.json", LOCAL)
    ref = pinned(ROOT_DIR / "audit.json", PIN)
    require(
        control["pin"] == PIN
        and control["translation"] == 40
        and control["growth"] == growth(),
        "archive counts",
    )
    others = control["others"]
    require(
        Counter(r["tag"] for r in others)
        == {"nested": 8, "reflected": 2, "bracketed": 1},
        "structural cases",
    )
    require({r["sign"] for r in others if "sign" in r} == {-1, 1}, "signed outputs")
    for r, t in zip(others, ref["rows"], strict=True):
        require(
            all(r[k] == t[k] for k in ("run", "wire", "law", "tag", "ic")),
            "matched controls",
        )
        if r["ic"] == "rand_sparse":
            require("counts" not in r and r["tag"] == "nested", "no salted replay")
            continue
        require(
            r["counts"] == t["counts"] and abs(r["scores"][0] - t["full"]) < 1e-9,
            "replayed support",
        )
        if r["tag"] == "reflected":
            require(
                r["scores"] == [4, 4]
                and r["first_full_high"] == 27
                and r["mirror"] == r["tail_two"] == 0
                and r["reduction"] < 3e-16,
                "expanding comb",
            )
        else:
            require(r["scores"][1] < 7e-6, "late control")
    hashes.update(translationcheck=PIN, translation_control=LOCAL)
    for key, prep, obs, claim, _ in claims():
        add(
            "translationcheck",
            RULE,
            prep,
            obs,
            "archived windows and support identities",
            claim,
            True,
            {
                "csr": LOCAL,
                "limit": "Five salted starts assessed by support only. Chiral names unclassified. No mobile identity inferred.",
            },
            grade=GRADE,
            fact_id="translation_" + key,
        )


def review(check):
    return {
        prefix + key: check(RULE, claim, prep=p, obs=obs, grade=GRADE)
        for key, prep, obs, claim, bad in claims()
        for prefix, p in (("translation_", prep), ("wrong_translation_", bad))
    }


if __name__ == "__main__":
    replay()
