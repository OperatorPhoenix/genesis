"""A planner sees a finite family and public transcripts only."""

from itertools import product

import numpy as np

from .kernel import law
from .runtime import require
from .worlds import audit

VIEWS = {
    "full": (0, 1, 2, 3, 4),
    "state": (0, 1, 2, 3, 4),
    "local": (0, 2),
    "boundary": (2,),
    "embedded": (3,),
    "macro": (2,),
}


def device(selector, hidden):
    require(selector in (0, 1) and hidden in (0, 1), "unknown apparatus")
    # Channels 0,1 are preparation sites. 3 is a physically downstream sensor.
    rows = [[], [], [(1, 4, (selector,))], [(1, 3, (2,))], [(1, 1 + 7 * hidden, (4,))]]
    return audit(law.GeneralHypergraphSpec.from_incoming(5, rows))


def observe(model, probe, view, ticks=3):
    require(
        view in VIEWS
        and len(probe) == 2
        and all(v in (0, 1) for v in probe)
        and 1 <= ticks <= 32,
        "access",
    )
    csr, st = device(*model)
    z = np.array([*probe, 0, 0, 0.5], float)
    frames = []
    for _ in range(ticks):
        z = st.step(z)
        if view == "macro":
            frames.append((int(z[2] > 0.9),))
        else:
            frames.append(tuple(float(z[j]) for j in VIEWS[view]))
    return (csr.csr_sha256 if view == "full" else None, tuple(frames))


def plan(models, allowed, view, ticks=3):
    """Minimize worst remaining class, then total unresolved pairs. No actual world input."""
    if not allowed or len(models) < 2:
        return None

    def score(probe):
        from collections import Counter

        c = Counter(observe(m, probe, view, ticks) for m in models)
        return max(c.values()), sum(i * i for i in c.values()), probe

    worst, _, choice = min(map(score, allowed))
    return choice if worst < len(models) else None


def experiment(actual, view, allowed=((0, 0), (1, 0), (0, 1), (1, 1)), ticks=3):
    candidates = list(product((0, 1), repeat=2))
    require(actual in candidates and (1, 1) in allowed, "missing calibration")
    log = []
    probe = (1, 1)
    while probe is not None:
        seen = observe(actual, probe, view, ticks)
        candidates = [m for m in candidates if observe(m, probe, view, ticks) == seen]
        log.append({"probe": probe, "seen": seen, "remaining": candidates})
        probe = plan(candidates, allowed, view, ticks)
    return {"view": view, "log": log, "remaining": candidates}


def verify():
    from .momentum import replay, seed
    from .quotients import forecast, learn

    trials = [
        experiment(actual, v) for actual in product((0, 1), repeat=2) for v in VIEWS
    ]
    for r in trials:
        require(
            len(r["remaining"])
            == {"boundary": 2, "embedded": 2, "local": 2, "macro": 4}.get(r["view"], 1),
            "identifiability",
        )
    require(
        observe((0, 0), (1, 0), "embedded") == observe((0, 1), (1, 0), "embedded"),
        "hidden leak",
    )
    require(len(experiment((1, 1), "embedded", ticks=1)["remaining"]) == 4, "latency")
    require(
        len(experiment((0, 1), "embedded", allowed=((1, 1),))["remaining"]) == 4,
        "permission",
    )
    # Only support displacements. Learn from a separate ring and first 100 observations.
    from .momentum import DATA

    train = []
    for seq, _, _ in DATA["cycles"]:
        r = replay(seed(seq[0], 12), 100)
        train.append(np.diff(r["positions"]).tolist())
    validation = []
    for width in (5, 6):
        model = learn(train, width)
        for stim in ("pulse", "negative", "none"):
            test = replay(seed(7, 51, 5, stim), 200)
            report = forecast(test["positions"], model, width)
            validation.append(
                {
                    "width": width,
                    "stimulus": stim,
                    "classes": len(model),
                    "ambiguous": sum(len(v) > 1 for v in model.values()),
                    **report,
                }
            )
    require(
        validation[0]["ambiguous"]
        and all(
            r["tested"] >= 189 and not r["failures"] and not r["ambiguous"]
            for r in validation[3:]
        ),
        "support prediction",
    )
    return {
        "trials": trials,
        "validation": validation,
        "views": VIEWS,
        "macro_threshold": 0.9,
        "embedded_sensor": 3,
        "scope": "External minimax planner. The supplied downstream sensor has no planner.",
    }
