"""Finite future equivalence modulo translation. No reduced prediction controls the reference."""

import numpy as np

from .momentum import DATA, META, build, collisions, finite, read, replay, seed
from .runtime import require


def refine(step, labels):
    require(
        step and set(step) == set(labels) and set(step.values()) <= set(step),
        "finite closure",
    )
    sizes = []
    witnesses = []
    while True:
        sizes.append(len(set(labels.values())))
        rules = {}
        representatives = {}
        seen = {}
        new = {}
        for x, y in step.items():
            a, b = labels[x], labels[y]
            if a in rules and rules[a] != b and len(witnesses) < len(sizes):
                witnesses.append([representatives[a], x, rules[a], b])
            rules[a] = b
            representatives[a] = x
            new[x] = seen.setdefault((a, b), len(seen))
        if len(seen) == sizes[-1]:
            return labels, rules, sizes, witnesses
        labels = new


def owner_tests():
    from .bench import owners

    owners()
    from arche_dynamics import _quotient_lumpability as q
    from arche_dynamics.schema import coerce_circuit

    from .kernel import law
    from .worlds import audit

    csr, _ = audit(
        law.GeneralHypergraphSpec.from_incoming(
            3, [[(1, 3, (0,))], [(1, 3, (1,))], [(1, 4, (2,))]]
        )
    )
    circuit = coerce_circuit(
        {
            "n_coords": 3,
            "row_off": csr.row_off,
            "edges": csr.edges,
            "sens_idx": [0, 1, 2],
        }
    )
    clone = q.audit_clone_collapse_and_equitability(
        circuit, [[0], [1], [2]], probe_inputs=[[0.5] * 3, [0] * 3, [0] * 3]
    )
    require(clone["n_cloned_column_pairs"] == 1, "clone control")
    order = q.audit_episode_order_commutator_curl(
        circuit, np.zeros(3, dtype="f"), [[0.5] * 3], [[0] * 3], 0
    )
    require(order["edit_commutator"] != 0, "commutator")
    return clone, order


def learn(shifts, width):
    """Only observed displacements enter. Retain ambiguous continuations."""
    require(width >= 1, "word length")
    out = {}
    for seq in shifts:
        for i in range(width, len(seq)):
            out.setdefault(tuple(seq[i - width : i]), set()).add(seq[i])
    return out


def forecast(track, model, width=6):
    decisions = []
    for t in range(width, len(track) - 1):
        window = track[t - width : t + 1]
        if None in window:
            continue
        key = tuple(np.diff(window))
        choices = model.get(key, set())
        if len(choices) != 1:
            continue
        pred = track[t] + next(iter(choices))
        decisions.append((t, pred, track[t + 1]))
    return {
        "tested": len(decisions),
        "failures": [e for e in decisions if e[1] != e[2]],
        "first": decisions[:3],
    }


def encounter_test():
    from .clock_trials import locate
    from .evidence import index, read
    from .microscope import archive_cut

    reports = []
    for key in ("0_parallel_-1_-1_0", "0_head_-1_-1_0", "1_head_-1_-1_0"):
        name, r = index()[key]
        a, b, v, c = read(name, r)
        require(not v.any(), "nonzero background")
        # Learn periodic displacement increments from isolated four-tick prefixes.
        predicted = np.zeros_like(c)
        for h in (a, b):
            coords = np.array([locate(z)[0] for z in h[:5]])
            delta = np.diff(coords, axis=0)
            period = next(
                i
                for i in (1, 2, 4)
                if np.array_equal(delta, np.tile(delta[:i], (4 // i, 1)))
            )
            pos = coords[0].copy()
            for t, z in enumerate(h):
                require(
                    np.array_equal(pos % r["n"], locate(z)[0]),
                    "isolated motion forecast",
                )
                for dy, dx in ((0, 0), (1, 0), (1, 1), (0, 1)):
                    predicted[t, *((pos + [dy, dx]) % r["n"]), 0] = 1
                pos += delta[t % period]
        failure = np.flatnonzero(
            (predicted[..., 0].astype(bool) != c[..., :2].any(-1)).any((1, 2))
        )
        onset = r["first"]
        cut = None
        if onset:
            row = r["receivers"][0]["row"]
            cut = archive_cut(key, onset, *divmod(row, c.shape[-1]))
        reports.append(
            {
                "id": key,
                "first_support_failure": int(failure[0]) if len(failure) else None,
                "first_raw": onset,
                "cut": cut,
                "hashes": r["hashes"],
            }
        )
    require(
        reports[0]["first_support_failure"] is None
        and reports[1]["first_support_failure"] is not None,
        "challenge",
    )
    return reports


def verify():
    clone, order = owner_tests()
    from arche_dynamics import _quotient_lumpability as q

    from theia_dynamics import emergence

    step = finite()
    heading = {s: read(seed(s))["j"] for s in step}
    labels, rule, sizes, witnesses = refine(step, heading)
    checks = []
    for label in (heading, labels):
        args = (list(step), step.__getitem__, label.__getitem__)
        a = q.cegar_split_macro_partition(*args)
        b = emergence.cegar_split_macro_partition(*args)
        require(a == b, "owner refinement")
        checks.append(a)
    require(
        not checks[0]["is_exact_congruence"] and checks[1]["is_exact_congruence"],
        "repair",
    )
    series = []
    for seq, _, _ in DATA["cycles"]:
        run = replay(seed(seq[0], 13), len(seq) + 6)
        series.append(np.diff(run["positions"]).tolist())
    model = learn(series, 6)
    require(
        len(model) == 65
        and all(len(x) == 1 for x in model.values())
        and any(len(x) > 1 for x in learn(series, 5).values()),
        "history length",
    )
    tests = []
    for n in (33, 129):
        for k, stim in enumerate(("pulse", "negative", "none")):
            run = replay(seed(7, n, 5, stim), 1031, (labels, rule))
            rec = run["trace"]
            prediction = forecast(run["positions"], model)
            require(
                prediction["tested"] >= 1019 and not prediction["failures"],
                "blind test",
            )
            expect = DATA["swaps"][k]
            require(
                not run["fallback"]
                and rec[5]["mask"] == expect["state"]
                and rec[-1]["unwrapped"] - rec[5]["unwrapped"] == expect["delta"],
                "swap",
            )
            tests.append(
                {
                    "n": n,
                    "stimulus": stim,
                    "release": rec[5],
                    "end": rec[-1],
                    "csr": run["csr"],
                    "prefix": rec[:26],
                    "prediction": prediction,
                }
            )
    stability = []
    for i in range(24):
        rng = np.random.default_rng(917 + i)
        z = seed(int(rng.choice(list(step))))
        for scale in (1e-12, 1e-4):
            z0 = z + rng.uniform(-scale, scale, z.shape)
            r = replay(z0, 64, (labels, rule))
            stability.append(
                {
                    "seed": 917 + i,
                    "scale": scale,
                    "initial": z0,
                    "final": r["trace"][-1],
                    "reentry": next((i for i, x in enumerate(r["trace"]) if x), None),
                    "fallback": r["fallback"],
                }
            )
    # An incoming front leaves the isolated domain. Keep reference state and reject surrogate.
    cut = DATA["rank"][0]
    z = seed(cut["left"], 39, 17) + seed(cut["right"], 39, 19 + cut["gap"])
    require(read(z) is None, "collision falsely admitted")
    return {
        "encounters": encounter_test(),
        "step": step,
        "labels": labels,
        "rule": rule,
        "sizes": sizes,
        "witnesses": witnesses,
        "owner": checks,
        "clone": clone,
        "commutator": order,
        "tests": tests,
        "stability": stability,
        "extinctions": collisions(),
        "collision_refusal": cut,
        "pins": DATA["pins"],
        "predictor": [[k, next(iter(v))] for k, v in sorted(model.items())],
        "cycles": len({m[0] for m in META.values()}),
        "hash": build(13)[0].csr_sha256,
    }
