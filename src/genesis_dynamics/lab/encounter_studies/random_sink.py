"""Autonomous random quadratic rows. All draws retained, including small exceptions."""

import json
from collections import Counter
from itertools import combinations, pairwise, product
from math import gcd

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

from .capacity import C, T, compile_rows
from .fabric_freeze import ROOT
from .stock_filter import require

OUT = ROOT / "work/geodesic_lab/natural"
PLAN = ((4, 64), (16, 12), (64, 12), (256, 8), (1024, 4))
STEPS = 96


def sinks(parent):
    n = len(parent)
    matrix = csr_matrix(
        (np.ones(2 * n), (np.arange(n).repeat(2), parent.ravel())), shape=(n, n)
    )
    count, label = connected_components(matrix, directed=True, connection="strong")
    out = []
    for k in range(count):
        ids = np.flatnonzero(label == k)
        if (label[parent[ids]] != k).any():
            continue
        depth = {int(ids[0]): 0}
        queue = list(depth)
        period = 0
        for u in queue:
            for v in parent[u].tolist():
                if v not in depth:
                    depth[v] = depth[u] + 1
                    queue.append(v)
                period = gcd(period, depth[u] + 1 - depth[v])
        require(len(depth) == len(ids) and period > 0, "sink traversal")
        out.append({"sites": ids.tolist(), "period": period})
    return sorted(out, key=lambda row: (-len(row["sites"]), row["sites"][0]))


def panel(n, k, control=None):
    rng = np.random.default_rng([831420, n, k])
    parent = np.array([rng.choice(n, 2, replace=False) for _ in range(n)])
    if control is not None:
        parent = control
    signs = rng.choice([-1, 1], n)
    graph = sinks(parent)
    ids = graph[0]["sites"]
    outside = sorted(set(range(n)).difference(*(g["sites"] for g in graph)))
    s = rng.choice([-1.0, 1.0], n)
    z = {
        "uniform": rng.uniform(-1, 1, n),
        "fair": s,
        "high": 0.6 * s,
        "mixed_high": rng.uniform(0.5, 1, n) * s,
    }
    for name, index in [
        ("inside", ids[0]),
        ("outside", outside[0] if outside else None),
    ]:
        if index is not None:
            z[name] = 0.6 * np.sqrt(n / (n - 1)) * s
            z[name][index] = 0
    z["tiny"] = 0.6 * s
    z["tiny"][ids[0]] = 2.0**-24 * s[ids[0]]
    data = {
        "n": n,
        "k": k,
        "parent": parent.tolist(),
        "signs": signs.tolist(),
        "sinks": graph,
        "outside": outside[:1],
        "trials": {},
    }
    for m in [8, 4]:
        rows = [
            [(int(sign), m, tuple(map(int, sorted(pair))))]
            for sign, pair in zip(signs, parent, strict=True)
        ]
        csr, step = compile_rows(rows)
        runs = {}
        for name, x in z.items():
            y = x.copy()
            sym = np.sign(x)
            zero = miss = None
            err = 0.0
            masks = []
            spread = []
            for t in range(STEPS + 1):
                signed = np.sign(y)
                if miss is None and not np.array_equal(signed, sym):
                    miss = t
                if not y.any() and zero is None:
                    zero = t
                masks.append(int(np.count_nonzero(y)))
                if name == "mixed_high" and m == 8:
                    spread.append(float(np.ptp(np.log(abs(y)))))
                if t == STEPS:
                    break
                u, v = parent.T
                p = m * y[u] * y[v]
                predicted = (
                    signs
                    * np.sign(p)
                    * np.maximum(0, abs(p) / (float(C) + abs(p)) - float(T))
                )
                y = step.step(y)
                err = max(err, float(abs(y - predicted).max()))
                sym = signs * sym[u] * sym[v]
            if name not in ("tiny", "uniform") and m == 8:
                require(miss is None, "signed propagation")
            if name == "outside" and m == 8:
                require(abs(y[ids]).min() >= 0.5, "sink protected")
            if (
                name in ("inside", "tiny")
                and len(graph) == 1
                and graph[0]["period"] == 1
                and m == 8
            ):
                require(zero is not None, "primitive extinction")
            if spread:
                require(
                    all(b <= 0.85 * a + 2e-15 for a, b in pairwise(spread)),
                    "contraction",
                )
            require(err < 1e-14, "native step")
            runs[name] = {
                "stock": float(x @ x),
                "minimum_sink_launch": float(min(abs(x[ids]))),
                "dead": zero,
                "sign_rule_first_miss": miss,
                "active": masks,
                "last_peak": float(abs(y).max()),
                "last_sink_min": float(min(abs(y[ids]))),
                "step_error": err,
                "log_spread": spread,
            }
        data["trials"][m] = {"csr": csr.csr_sha256, "runs": runs}
    return data


def census():
    counts = Counter()
    controls = {}
    for pairs in product(combinations(range(4), 2), repeat=4):
        parent = np.array(pairs)
        graph = sinks(parent)
        key = str([(len(g["sites"]), g["period"]) for g in graph])
        counts[key] += 1
        if (len(graph) > 1 or graph[0]["period"] > 1) and key not in controls:
            controls[key] = panel(4, 0, parent)
    return {"counts": dict(counts), "examples": controls}


def run():
    rows = [panel(n, k) for n, count in PLAN for k in range(count)]
    cases = census()
    print(cases["counts"])
    for key, r in cases["examples"].items():
        print(key, r["trials"][8]["runs"]["inside"]["active"][:10])
    (OUT / "random_sink.json").write_text(
        json.dumps({"seed": 831420, "steps": STEPS, "rows": rows, "four": cases})
    )
    for n, _ in PLAN:
        group = [r for r in rows if r["n"] == n]
        print(
            n,
            len(group),
            sum(len(r["sinks"]) == 1 for r in group),
            sum(r["sinks"][0]["period"] == 1 for r in group),
            sum(len(r["sinks"][0]["sites"]) > 0.49 * n for r in group),
        )
        for m in (8, 4):
            print(
                m,
                {
                    name: [
                        len(v),
                        sum(t["dead"] is not None for t in v),
                        sum(t["sign_rule_first_miss"] is not None for t in v),
                    ]
                    for name in group[0]["trials"][m]["runs"]
                    if (
                        v := [
                            r["trials"][m]["runs"][name]
                            for r in group
                            if name in r["trials"][m]["runs"]
                        ]
                    )
                },
            )


if __name__ == "__main__":
    run()
