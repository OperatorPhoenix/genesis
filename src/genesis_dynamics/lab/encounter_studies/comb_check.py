"""Independent decimal prefix and finite-precision cross-check of two archived wires."""

import runpy
from decimal import Decimal as D
from decimal import localcontext
from math import prod

import numpy as np

from ..kernel import law
from .audit import write
from .fabric_freeze import pinned
from .screen import OUT
from .stock_filter import require
from .translation_check import LANE, PIN, ROOT_DIR, growth

COMB = "67b3ae73194a68646dff0021d72e450c791ce9e42e4baf7dc0a3fa35a0e4deb4"
BASIN = "c117305066a54e645998ae666e91404f090a76c22fae6c9ef71e61285071dae4"


def prefix(terms, centers):
    with localcontext() as context:
        context.prec = 900
        t = D(2) ** -20
        offset = D(16) / 11
        values = [D(0)] * 64
        values[32:34] = [D(".8"), D(".0001")]

        def step(x, i):
            weights = [m * prod(x[(i + j) % 64] for j in q) for _, m, q in terms]
            z = sum(s * w for (s, _, _), w in zip(terms, weights, strict=True)) / (
                offset + sum(map(abs, weights))
            )
            return max(D(0), z - t) + min(D(0), z + t)

        errors = []
        for n in range(321):
            values = [step(values, j) for j in range(64)]
            if n >= 319:
                p = centers[n - 319]
                errors.append(
                    float(
                        max(
                            abs(x - D(z) / 2**128)
                            for x, z in zip(values, p, strict=True)
                        )
                    )
                )
        return errors


def derivative(terms, x):
    jac = np.zeros((64, 64))
    for i in range(64):
        a, b = 0.0, 16 / 11
        da = np.zeros(64)
        db = np.zeros(64)
        for sign, m, q in terms:
            js = [(i + t) % 64 for t in q]
            val = m * prod(x[j] for j in js)
            a += sign * val
            b += abs(val)
            for h, j in enumerate(js):
                dv = m * prod(x[l] for l in js[:h] + js[h + 1 :])
                da[j] += sign * dv
                db[j] += np.sign(val) * dv
        jac[i] = (da - db * (a / b)) / b
    return jac


def replay():
    doc = pinned(ROOT_DIR / "audit.json", PIN)
    comb = pinned(ROOT_DIR.parent / "combfront/audit.json", COMB)
    proof = pinned(ROOT_DIR.parent / "secondbasin/audit.json", BASIN)
    models = {
        w.law_id: w
        for w in runpy.run_path(str(LANE / "stencil_library.py"))[
            "build_track_a_1d_random_sweep"
        ](240)
    }
    out = {}
    for target in comb["native"]:
        name = target["law"]
        terms = models[name].species_terms[0]
        spec = law.HomogeneousLatticeSpec(
            shape=(64,),
            terms=tuple(law.StencilTerm(*q) for q in terms),
            config=law.ArcheConfig.canonical(),
            name=name,
        )
        csr = spec.compile()
        require(
            next(r["wire"] for r in doc["rows"] if r["law"] == name) == csr.csr_sha256,
            "archive hash",
        )
        native = law.FastCSRStepperF64(csr)
        tests = {}
        for case, control in target["probes"].items():
            x = np.zeros(64)
            x[32] = {
                "weak": 0.1,
                "one_survivor": 0.7611146577821641,
                "delete_all": 0,
            }.get(case, 0.8)
            if case.startswith("plus"):
                x[32 + int(case[-1])] = 0.0001
            hist = [x]
            for _ in range(321):
                hist.append(native.step(hist[-1]))
            test = [
                float(hist[1][32]),
                int((abs(hist[100]) > 0.5).sum()),
                float(max(abs(hist[100] - hist[98]))),
            ]
            require(test == control, "native first 100")
            tests[case] = {
                "check": test,
                "support": [int(np.count_nonzero(v)) for v in hist[-2:]],
                "negative": [int((v < 0).sum()) for v in hist[-2:]],
                "split": float(max(abs(hist[-2] - hist[-1]))),
            }
            if case == "spark":
                baseline = hist[1]
            if case == "plus3":
                require(np.array_equal(baseline, hist[1]), "one tick merger")
            if case == "plus1" and "179" in name:
                centers = np.array(proof["centers"], dtype=float) / float(
                    proof["scale"]
                )
                tests[case]["native_distance"] = float(np.max(abs(hist[-2:] - centers)))
                tests[case]["decimal_distance"] = prefix(terms, proof["centers"])
                a, b = [derivative(terms, x) for x in centers]
                tests[case]["jet16"] = [
                    float(np.linalg.norm(np.linalg.matrix_power(m, 8), np.inf))
                    for m in (b @ a, a @ b)
                ]
        out[name] = tests
    write("comb_check", out)


REPLAY = "c6614a7389c80c23e1f1b1695428f6c6725d89beb289c227dea480435a95e0ed"
RULE = "archived canonical A5 134 and 179, symmetric ±2 squared parents on single residue support"
GRADE = "analytic reduction and directed certificate with independent finite replay"


def claims():
    yield (
        "growth",
        "one residue class mod four on the infinite line, adjacent pair four apart of magnitude ≥.5",
        "three steps",
        "at least three consecutive comb sites ≥.5",
        "full arbitrary background",
    )
    yield (
        "torus",
        "64 periodic sites, isolated .8 spark",
        "asymptotic magnitudes",
        "homogeneous alternating comb on 16 sites per phase",
        "a traveling localized packet",
    )
    yield (
        "merge",
        "same spark and extra +.0001 at offset +3",
        "one step",
        "same full state as spark alone",
        "extra signal at +1",
    )
    yield (
        "basin",
        "179 only, 64 periodic sites, .8 at 32 and .0001 at 33, zero elsewhere",
        "limit after certified 320 tick prefix",
        "attracting distinct two-cycle, full support, 21 negatives per phase, phase gap >.4",
        "134 with the same launch",
    )


def register(add, hashes):
    proof = pinned(ROOT_DIR.parent / "secondbasin/audit.json", BASIN)
    front = pinned(ROOT_DIR.parent / "combfront/audit.json", COMB)
    check = pinned(OUT / "comb_check.json", REPLAY)
    require(
        proof["pins"]
        == {"translationcheck/audit.json": PIN, "combfront/audit.json": COMB}
        and front["pins"]["translationcheck/audit.json"] == PIN,
        "comb dependencies",
    )
    require(
        min(growth()[-1][1:4]) > 0.5 and front["contraction"] == "352/361",
        "growth control",
    )
    for trial in front["native"]:
        probes = check[trial["law"]]
        require(
            {key: row["check"] for key, row in probes.items()} == trial["probes"],
            "native controls",
        )
        require(probes["spark"] == probes["plus3"], "merged outcomes")
    alt = check["A5_rand1d_sig_179_r2"]["plus1"]
    require(
        alt["negative"] == proof["negative"] == [21, 21]
        and alt["support"] == [64, 64]
        and alt["split"] > 0.4,
        "signed cycle",
    )
    require(
        alt["native_distance"] < 1e-14 and max(alt["decimal_distance"]) < 1e-36,
        "phase replay",
    )
    require(
        proof["prefix"] == 320
        and proof["block"] == 16
        and proof["contraction"] == "49/100",
        "basin scope",
    )
    for norm, bounds in zip(alt["jet16"], proof["price_ceiling_e8"], strict=True):
        require(
            len(bounds) == 16
            and max(map(int, bounds)) < 400000000
            and norm < int(bounds[-1]) * 1e-8 < 0.45,
            "ordered derivative",
        )
    hashes.update(secondbasin=BASIN, combfront=COMB, comb_check=REPLAY)
    for name, prep, obs, claim, _ in claims():
        add(
            "secondbasin" if name == "basin" else "combfront",
            RULE,
            prep,
            obs,
            "specified regime",
            claim,
            True,
            {
                "crosscheck": REPLAY,
                "limit": "The integer proof supplies the basin certificate. Decimal and binary replays are finite controls. No general basin price.",
            },
            grade=GRADE,
            fact_id="comb_" + name,
        )


def review(check):
    return {
        prefix + name: check(RULE, claim, prep=p, obs=obs, grade=GRADE)
        for name, prep, obs, claim, bad in claims()
        for prefix, p in (("comb_", prep), ("wrong_comb_", bad))
    }


if __name__ == "__main__":
    replay()
