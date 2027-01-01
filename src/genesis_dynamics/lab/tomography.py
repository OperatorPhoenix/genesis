"""Separate active oracle, recorded samples and idealized access to scalar minors."""

from fractions import Fraction as F

import numpy as np

from .kernel import law
from .runtime import require
from .worlds import audit


def circuit(rows):
    require(
        len(rows) > 0
        and all(
            s in (0, 1)
            and 1 <= m <= 8
            and 1 <= len(ids) <= 3
            and all(0 <= i < len(rows) for i in ids)
            for row in rows
            for s, m, ids in row
        ),
        "positive native family",
    )
    return audit(law.GeneralHypergraphSpec.from_incoming(len(rows), rows))[0]


def forest(widths, edges):
    from theia_dynamics import forest_tomography_and_multiscale_shears as f

    require(
        0 < len(widths) <= 12
        and all(v > 0 for v in widths)
        and all(0 <= i < j < len(widths) and v > 0 for (i, j), v in edges.items()),
        "positive undirected forest queries",
    )
    mat = f.build_symmetric_coupling_matrix(widths, edges)
    require(
        all(row[i] > sum(row) - row[i] for i, row in enumerate(mat)),
        "strict dominance",
    )
    l, s, p = f.query_scalar_volume_minors(mat)
    result = f.bipartition_free_forest_tomography(l, s, p)
    return {
        "queries": [l, s, [[i, j, v] for (i, j), v in p.items()]],
        "accepted": result.is_certified_forest,
        "reason": result.refusal_reason,
        "widths": result.recovered_widths,
        "edges": [
            [i, j, v] for (i, j), v in sorted(result.recovered_amplitudes.items()) if v
        ],
    }


def verify():
    from .bench import owners

    owners()
    from theia_dynamics import inverse_graph_id as inv
    from theia_dynamics import readout, schema

    rows = [[(1, 3, (0,)), (0, 2, (1, 1))], [(1, 5, (0, 1, 1)), (1, 2, (1,))]]
    csr = circuit(rows)
    inc = schema.csr_to_exact_incoming(csr)
    expected = inv.canonical_edge_set(inc)
    trace = []

    def oracle(z, u):
        y = readout.recon_step_exact(inc, z, u)["z_recon"]
        trace.append([z, u, y])
        return y

    g, n = inv.recover_positive_cone_hypergraph_exact(oracle, 2)
    require(expected == inv.canonical_edge_set(g), "active recovery")
    rng = np.random.default_rng(384)
    # A corpus of independent recorded transitions, not one long exact orbit.
    z, u = [
        [[F(int(x), 100) for x in row] for row in rng.integers(1, 98, (64, 2))]
        for _ in range(2)
    ]
    y = [law.step_exact_fraction(csr, a, b) for a, b in zip(z, u)]
    good = inv.recover_passive_trajectory_exact(z, u, y)
    bad = inv.recover_passive_trajectory_exact(z[:1] * 64, u[:1] * 64, y[:1] * 64)
    require(
        good["status"] == "RECOVERED_EXACT"
        and inv.canonical_edge_set(good["recovered"]) == expected
        and bad["status"] == "RANK_DEFICIENT",
        "rank test",
    )
    noisy = []
    for eps in (0, 1e-9, 1e-6, 1e-4):
        perturbed = np.array(y, float) + eps * rng.uniform(-1, 1, (len(y), 2))
        r = inv.recover_passive_trajectory_lstsq(
            np.array(z, float), np.array(u, float), perturbed
        )
        noisy.append(
            {
                "eps": eps,
                "status": r["status"],
                "correct": "recovered" in r
                and inv.canonical_edge_set(r["recovered"]) == expected,
                "error": r.get("max_rounding_error"),
            }
        )
    require(noisy[0]["correct"], "noiseless fit")
    poles = []
    xs = [F(i, 10) for i in range(1, 5)]
    a = F(16, 11)
    for channels in ([(2, 1), (5, 3)], [(2, 1), (2, 3)], [(2, 4)]):
        ys = []
        for x in xs:
            s = sum(b * m * x / (a + m * x) for m, b in channels)
            ys.append(s / (a + s))
        report = inv.recover_hidden_pole_residue_exact(xs, ys)
        poles.append(
            {"planted": channels, "y": ys, "inferred": report["recovered_channels"]}
        )
    require(
        poles[1]["y"] == poles[2]["y"]
        and poles[1]["inferred"] == poles[2]["inferred"]
        and len(poles[0]["inferred"]) == 2,
        "merged poles",
    )
    tree = forest([5] * 4, {(0, 1): 1, (0, 2): 1, (2, 3): 2})
    loop = forest([5] * 4, {(0, 1): 1, (1, 2): 1, (2, 3): 1, (0, 3): 1})
    require(
        tree["accepted"]
        and tree["edges"] == [[0, 1, 1], [0, 2, 1], [2, 3, 2]]
        and not loop["accepted"],
        "forest test",
    )
    return {
        "csr": csr.csr_sha256,
        "seed": 384,
        "probe_count": n,
        "trace": trace,
        "recovered": sorted(expected),
        "recorded": [z, u, y],
        "ranks": [good["node_ranks"], bad["node_ranks"]],
        "noise": noisy,
        "poles": poles,
        "x": xs,
        "hidden_scope": "tau=0 parallel excitatory channels",
        "forest": [tree, loop],
    }
