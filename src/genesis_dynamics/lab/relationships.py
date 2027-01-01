"""Relational closure under fixed potential adjacency, with distinct external deletion control."""

import numpy as np

from .inventory import convert
def load():
    raise FileNotFoundError('Historical geodesic_campaign archive not mounted')
from .runtime import digest, require


def owner():
    load()
    from geodesic_campaign.relational.arc5a_cosmology_expansion import (
        exp_part2_spacefree,
    )

    return exp_part2_spacefree


def evolve(w, mod, m=5, b=1, h=2):
    square = w * w
    norms = square.sum(1)
    comp = w * np.maximum(0, norms[:, None] + norms[None, :] - 2 * square)
    s = m * square + b * (w @ w)
    z = mod.shrink_tau_np(s / (mod.C_CANON + s + h * comp), mod.TAU_CANON)
    np.fill_diagonal(z, 0)
    return z


def graph(n=24, p=0.2, seed=442, steps=12, mode="dynamic", mod=None):
    mod = mod or owner()
    require(
        6 <= n <= 96
        and 0 <= p <= 1
        and 2 <= steps <= 64
        and mode in ("dynamic", "frozen", "fade", "delete"),
        "study",
    )
    rng = np.random.default_rng(seed)
    w = np.triu(rng.uniform(0.15, 0.75, (n, n)) * (rng.random((n, n)) < p), 1)
    w = w + w.T
    initial = w.copy()
    perm = rng.permutation(n)
    err = abs(evolve(w[perm][:, perm], mod) - evolve(w, mod)[perm][:, perm]).max()
    require(err < 1e-12, "permutation check")
    records = []
    for t in range(steps + 1):
        if t in (0, steps // 2, steps):
            d, f, c, mean, diam = mod.all_pairs_bfs(w > 0)
            nodes = np.flatnonzero(np.diag(d) == 0)
            dim, balls = mod.estimate_ball_dimension(d, nodes)
            arrivals = mod.measure_physical_signal_arrival(w, [0, 1, 2])
            times = arrivals["0.1"]
            neighbors = (w[:3] > 0) & (times > 0)
            records.append(
                {
                    "tick": t,
                    "weights": w.copy(),
                    "degree": np.count_nonzero(w) / n,
                    "largest": f,
                    "components": c,
                    "mean_giant": mean,
                    "diameter": diam,
                    "clustering": mod.clustering_coefficient(w > 0),
                    "balls": balls,
                    "fit": dim,
                    "arrivals": arrivals,
                    "reached": int((times > 0).sum()),
                    "ruler": times[neighbors].mean() if neighbors.any() else None,
                }
            )
        if mode == "dynamic":
            w = evolve(w, mod)
        if mode == "fade":
            w = w * 0.5
        if mode == "delete" and t == steps // 2 - 1:
            w[: n // 2, n // 2 :] = 0
            w[n // 2 :, : n // 2] = 0
    return {
        "n": n,
        "p": p,
        "seed": seed,
        "mode": mode,
        "start": digest(initial),
        "perm": perm,
        "error": err,
        "records": records,
    }


def probes(L=80, steps=60, clock_steps=1200):
    import json

    load()
    from geodesic_campaign.experiments.lane567_geometry import (
        lane6_causal_geometry as g,
    )

    require(
        80 <= L <= 128 and 60 <= steps <= 180 and 1000 <= clock_steps <= 3000,
        "probe budget",
    )
    field = g.run_1d_multiprobe_experiment(L=L, steps=steps)
    horizon = g.run_causal_horizon_and_trapping_audit(L=L, steps=steps)
    clocks = g.run_universal_lapse_clocks_g7(L=L, steps=clock_steps)
    # Use one probe as the universal prediction. No fit on held-out mechanisms.
    delay = [field[f"path_P{i}_delta_t_centroid"] for i in range(1, 4)]
    times = [
        [a["C" + str(i)]["factor_T_over_Tinf"] for a in clocks["by_distance"]]
        for i in range(1, 4)
    ]

    def compare(data):
        out = []
        for test in data[1:]:
            pairs = [
                (x, y)
                for x, y in zip(data[0], test)
                if x is not None and y is not None and np.isfinite([x, y]).all()
            ]
            require(len(pairs) > 1, "insufficient matched probes")
            out.append({"pairs": pairs, "max_error": max(abs(x - y) for x, y in pairs)})
        return out

    return json.loads(
        json.dumps(
            {
                "delays": compare(delay),
                "periods": compare(times),
                "horizon": horizon,
                "field": {k: v for k, v in field.items() if k != "_viz"},
                "clocks": {k: v for k, v in clocks.items() if k != "_viz"},
            },
            default=convert,
        ),
        parse_constant=lambda _: None,
    )


def verify():
    mod = owner()
    reports = [
        graph(n, p, mode=m, mod=mod)
        for n in (12, 24, 48)
        for p in (0.2, 1)
        for m in ("dynamic", "frozen", "fade", "delete")
    ]
    _, b, c, d = [x["records"][-1] for x in reports[-4:]]
    require(
        b["diameter"] == c["diameter"] == 1
        and c["reached"] < b["reached"]
        and d["components"] == 2,
        "attenuation vs cut",
    )
    tests = probes()
    require(
        max(r["max_error"] for r in tests["periods"]) > 0.01
        and max(r["max_error"] for r in tests["delays"]) > 0.1,
        "probe challenge",
    )
    return {
        "graphs": reports,
        "probes": tests,
        "scope": "Arc 5A shunt-only closure, widths 5/1/2, relaxed degree, no imposed boundary. Frozen snapshot ruler, 25 ticks.",
    }
