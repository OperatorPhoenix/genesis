"""Keep supply, flux, translated returns and amplitude-only sensitivity distinct."""

import hashlib
from fractions import Fraction as F

import numpy as np

from .fabric_freeze import ROOT, pinned
from .ground_packet import GRADE, GUARD, RULE
from .stock_filter import require

PINS = {
    "sharedpair": "3603c282f9deaf379e20004a959c9448f382a4e6e32c961631123bdff70bc532",
    "bridgeflow": "628ae55fcfef203e5cdc505a0435391a0d592f294f3b6f73a7d5c1bf8a0bb753",
    "pairshape": "a34fcabbdc13aa326a2306c51b327abd185ac76db10d817f056935efe681aba8",
}
LOCAL = ROOT / "work/geodesic_lab/natural"
TRIAL = GUARD + ", gap 18 unlike A0 B1 timing clocks, shared launch scalars"
TURN = TRIAL + ", ±.01 at tick 1024 on one core ±4"
FREE = "one A timing, fixed cuts through W+1 sites"
FIT = "four consecutive translated A power fits, independently chosen phases and shifts"
SIGNED = "four A frames at one shift with advancing phase and fixed class signs"
SORTED = "top eight amplitudes per lineage vs any independent baseline ticks 0..4096"
LAB = "retrospective binary64, finite saved frames"
CLAIMS = [
    (
        "sharedpair",
        "pair_supply",
        GUARD + ", two classwise orthogonal nominal clocks",
        "cyclic relative offsets",
        "only offsets 1 and 3 fit class caps before extras",
    ),
    (
        "sharedpair",
        "pair_distance",
        GUARD
        + ", two diverging anchors with minimum persistent local limits and limsup surplus <M",
        "arbitrarily small fixed-power edits on both with compensation",
        "distance to clearing launches tends to zero",
    ),
    (
        "bridgeflow",
        "pair_current",
        GUARD,
        FREE,
        "variation of averaged right stock bounded by integrated corridor stock divided by W",
    ),
    (
        "bridgeflow",
        "pair_point",
        GUARD
        + ", only two point corrections parallel to one vector, both projections nonzero",
        "band center coherent source",
        "nonzero cancellation requires even separation",
    ),
    (
        "pairshape",
        "pair_fit",
        TRIAL,
        FIT,
        "three translated recoveries each, no fourth through tick 4096",
    ),
    (
        "pairshape",
        "pair_signed",
        TRIAL,
        SIGNED,
        "selected fits near those episodes have center gaps 16,14,12",
    ),
    (
        "pairshape",
        "pair_sensitive",
        TURN,
        SORTED,
        "four joint lower bounds exceed every same-tick isolated peak gain",
    ),
    (
        "pairshape",
        "pair_delay",
        TRIAL + ", lag orientations by four ticks locally on one bank at 1024",
        "unchanged partner " + FIT,
        "one recovery each through tick 4096",
    ),
    (
        "pairshape",
        "pair_removed",
        TRIAL + ", delete one signal at 1024 preserving medium",
        FIT,
        "each survivor stays above .10 through last available A read",
    ),
    (
        "pairshape",
        "pair_flow",
        TRIAL,
        "cut 9→10, ticks 1..1024",
        "both lineages have absolute traffic >.05 and absolute net <.001, active middle",
    ),
]


def ranks(states):
    p = np.hypot(states[:, 3::2], states[:, 4::2])
    p[1::2] = p[1::2, ::-1]
    v = np.partition(p, -8, axis=2)[:, :, -8:]
    top = np.sort(v, axis=2)
    outside = 2.047749305 - (p * p).sum(2)
    return top, top[:, :, 0] ** 2 > outside


def direct(doc):
    lag = doc["lag"]

    def load(name):
        name += ".npz"
        path = LOCAL / name
        pins = doc["follow"]["hashes"] if name.startswith("follow") else lag["files"]
        require(
            hashlib.sha256(path.read_bytes()).hexdigest() == pins[name], "pair archive"
        )
        with np.load(path) as f:
            return f["states"]

    baseline = load("follow_base")
    vectors, seen = ranks(baseline)
    require(seen.all(), "baseline coverage")
    gains = lag["gains"]
    result = {}
    for side in (0, 1):
        for sign in (-1, 1):
            tag = f"{side}_{sign}"
            row = gains["pair" + tag]
            expected, t = row["independent_lower"]
            w = load("lag_pair" + tag)
            change = np.linalg.norm(w[0] - baseline[1024])
            v, valid = ranks(w)
            j = t - 1024
            costs = np.linalg.norm(vectors - v[j], axis=2)
            per = np.where(valid[j], costs.min(0), 0.0)
            lower = np.linalg.norm(per) / change
            k = row["aligned_tick"] - 1024
            peak = np.linalg.norm(v[k, :, -1] - vectors[k + 1024, :, -1]) / change
            require(
                valid[k].all()
                and abs(peak - row["aligned_lower"]) < 1e-8
                and peak > 23.76,
                "aligned gain",
            )
            require(abs(lower - expected) < 1e-8 and lower > 2.46, "independent gain")
            require(gains["solo" + tag]["peak"] < 1.814, "solo gain")
            result[tag] = [
                t,
                float(lower),
                costs.argmin(0).tolist(),
                valid[j].tolist(),
                float(peak),
            ]
    return result


def verify(docs):
    supply, flow, study = (docs[k] for k in PINS)
    for i, r in enumerate(supply["rows"]):
        require(
            r["offset"] == i
            and (min(map(F, r["lower"])) > 0 if i % 2 else min(map(F, r["upper"])) < 0),
            "registration",
        )
    require(
        flow["point_carrier"] == [2.0, 0.0] * 10
        and all(
            F(y) == F(4, r + 1) and F(x) == F(r + 1, 2) for r, x, y in flow["rows"]
        ),
        "bridge",
    )
    events = study["follow"]["results"]
    l, r = [events[f"base{i}"]["episodes"] for i in range(2)]
    require(
        [y["best"][3] - x["best"][3] for x, y in zip(l, r, strict=True)]
        == [16, 14, 12],
        "signed centers",
    )
    traffic = study["lag"]["traffic"][0]
    require(
        traffic["begin"] == 1
        and traffic["end"] == 1024
        and min(traffic["variation"]) > 0.05
        and max(map(abs, traffic["net"])) < 0.001
        and study["lag"]["minimum_mid_h"] > 0,
        "active middle",
    )
    for i in range(2):
        survivor = events[f"delete{i}{i}"]
        require(
            survivor["high"] == survivor["samples"]
            and events[f"solo{i}{i}"]["peak"] < 0.05,
            "unlike controls",
        )
        ev = study["lag"]["gains"][f"delay{i}"]["events"]
        require(
            [sum(b is not None for _, b in a) for a in ev] == [i, 1 - i], "delay order"
        )
    return direct(study)


def register(add, hashes):
    docs = {
        k: pinned(ROOT / "work/geodesic_correspondence" / k / "audit.json", v)
        for k, v in PINS.items()
    }
    evidence = verify(docs)
    hashes.update(PINS)
    for key, name, p, o, k in CLAIMS:
        empirical = key == "pairshape"
        add(
            key,
            RULE,
            p,
            o,
            "through native tick 4096" if empirical else "A walks",
            k,
            True,
            {
                "pin": PINS[key],
                "gain_checks": evidence if empirical else None,
                "limit": "No minimum identity, stability or asymptotic survival inference. Signed fits and shape fits use separate criteria.",
            },
            grade=LAB if empirical else GRADE,
            fact_id=name,
        )


def review(check):
    out = {
        name: check(RULE, k, prep=p, obs=o, grade=LAB if key == "pairshape" else GRADE)
        for key, name, p, o, k in CLAIMS
    }
    for idx, p, o in [
        (1, TRIAL, "finite distance"),
        (3, TRIAL, "distributed active middle"),
        (4, TRIAL, "fixed origins"),
        (6, TURN, "permanent stability"),
        (7, TRIAL, "without edits"),
    ]:
        key, _, _, _, k = CLAIMS[idx]
        out["pair_wrong_" + str(idx)] = check(
            RULE, k, prep=p, obs=o, grade=LAB if key == "pairshape" else GRADE
        )
    return out
