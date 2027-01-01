"""Autonomous one-tick edge cuts followed by unmodified rollout."""

from fractions import Fraction as F

import numpy as np

from .kernel import law
from .runtime import require
from .worlds import audit


def output(s, d):
    y = s / (16 / 11 + d)
    return np.sign(y) * max(abs(y) - 2**-20, 0.0)


def inspect(st, z, row, edges, ticks=4):
    """Local edge numbers. All derivatives are right directional."""
    from .response import tangent

    require(0 <= row < z.size == st.n and 1 <= ticks <= 32, "event")
    lo, hi = map(int, st.csr.row_off[row : row + 2])
    require(
        0 < len(edges) <= hi - lo
        and len(set(edges)) == len(edges)
        and all(type(i) == int and 0 <= i < hi - lo for i in edges),
        "cohort",
    )
    x = z.flatten()
    ids = np.column_stack([j[lo:hi] for j in (st.j0, st.j1, st.j2)])
    p = np.where(ids < 0, 1, x[ids]).prod(1)
    signal = st.sm_f64[lo:hi] * p
    load = st.m_f64[lo:hi] * abs(p)

    def mute(c):
        keep = np.ones(len(p), bool)
        keep[c] = False
        return output(signal[keep].sum(), load[keep].sum())

    base = mute([])
    single = [base - mute([i]) for i in edges]
    joint = base - mute(edges)
    sources = []
    for j in sorted(set(ids[edges].ravel()) - {-1}):
        w = np.zeros_like(x)
        w[j] = 1
        y = x.copy()
        y[j] = 0
        sources.append([int(j), x[j], tangent(st, x, w)[row], base - st.step(y)[row]])
    a = x.copy()
    b = x.copy()
    history = []
    for t in range(ticks):
        a, b = st.step(a), st.step(b)
        if t == 0:
            require(abs(base - a[row]) < 1e-12, "row reconstruction")
            if joint != 0:
                b[row] = mute(edges)
        changes = np.flatnonzero(a != b)
        history.append(
            {
                "tick": t + 1,
                "count": len(changes),
                "first": int(changes[0]) if changes.size else None,
                "peak": abs(a - b).max(),
                "target": a[row] - b[row],
            }
        )
    return {
        "row": row,
        "edges": edges,
        "signal": signal.sum(),
        "load": load.sum(),
        "pre": signal.sum() / (16 / 11 + load.sum()),
        "base": base,
        "joint": joint,
        "single": single,
        "interaction": joint - sum(single),
        "sources": sources,
        "history": history,
    }


def residual(key):
    from .encounters import board, witness
    from .evidence import index, read

    name, r = index()[key]
    t = r["first"]
    require(name == "pairs" and t, "no departure")
    a, b, v, c = read(name, r)
    csr, st = board(r["buffered"], r["n"])
    require(
        csr.csr_sha256 == r["csr"]
        and not v.any()
        and np.array_equal(c[t - 1], a[t - 1] + b[t - 1]),
        "precondition",
    )
    out = []
    for i in np.flatnonzero(c[t] != a[t] + b[t]):
        rec = witness(st, a[t - 1].ravel(), b[t - 1].ravel(), i)
        x, y, both = rec["signal_load"]
        pooled = output(*np.add(x, y))
        shared = pooled - output(*x) - output(*y)
        mixed = output(*both) - pooled
        raw = (c[t] - (a[t] + b[t])).flat[i]
        require(abs(raw - shared - mixed) < 1e-12, "residual")
        edges = [
            j
            for j in range(int(csr.row_off[i + 1] - csr.row_off[i]))
            if np.prod(
                c[t - 1].ravel()[
                    list(law.edge_factors(csr.edges, int(csr.row_off[i]) + j))
                ]
            )
        ]
        out.append(
            dict(
                **rec,
                raw=raw,
                pooled=shared,
                extra=mixed,
                cut=inspect(st, c[t - 1], int(i), edges, 2) if edges else None,
            )
        )
    return {"key": key, "tick": t, "rows": out, "hashes": r["hashes"]}


def verify():
    from .bench import owners

    owners()
    from theia_dynamics import (
        causal_safety,
        leverage,
        readout,
        resultant,
        steering_calculus,
    )
    from theia_dynamics.schema import csr_to_exact_incoming

    from .evidence import index

    rows = [[(1, 2, (i,))] for i in range(3)] + [[(1, 4, (0,)), (0, 3, (2,))]]
    csr, st = audit(law.GeneralHypergraphSpec.from_incoming(4, rows))
    inc = csr_to_exact_incoming(csr)
    z = [F(1, 2)] * 3 + [F(0)]
    x = np.array(z, float)
    local = inspect(st, x, 3, [0, 1])
    truth = readout.recon_step_exact(inc, z)["z_recon"][3]
    hist = [x.astype("f")]
    for _ in range(3):
        hist.append(law.step_f32_csr(csr, hist[-1]))
    forces = readout.recon_step_f32(csr, hist[0])
    cohort = leverage.exact_cohort_removal_shift(csr, forces, 3, [3, 4])
    require(
        abs(float(truth) - local["base"]) < 1e-12
        and abs(cohort["z_drop_intact_minus_removed"] - local["joint"]) < 1e-12,
        "cohort",
    )
    dag = leverage.decompile_backward_leverage_dag(csr, hist, [None] * 3, 3, horizon=3)
    locus = resultant.trace_spacetime_resultant_locus(csr, hist, None, 3)
    twins = [
        causal_safety.run_pearl_counterfactual_twin(
            inc, z_factual=z, outcome_coord=3, observed_next_z=truth, do_targets={j: 0}
        )
        for j in range(3)
    ]
    outcomes = [r["counterfactual_twin_next_z"] for r in twins]
    require(
        outcomes[0] == 0 and outcomes[1] == round(float(truth), 6) < outcomes[2],
        "bystander",
    )
    jac = steering_calculus.step_with_jacobian_f64(inc, x, np.zeros(4))[2]
    require(
        all(abs(jac[3, j] - d) < 1e-12 for j, _, d, _ in local["sources"]),
        "sensitivity",
    )
    records = []
    for mixed in (False, True):
        key = next(
            k
            for k, (n, r) in index().items()
            if n == "pairs"
            and (not mixed or r["buffered"])
            and any(
                d["mixed"] == mixed and (mixed or d["shared"]) for d in r["receivers"]
            )
        )
        records.append(residual(key))
    require(
        any(
            not r["mixed"] and abs(r["pooled"]) > 1e-8 and abs(r["extra"]) < 1e-12
            for r in records[0]["rows"]
        ),
        "pooled only",
    )
    return {
        "local": local,
        "truth": str(truth),
        "cohort": cohort,
        "dag": dag,
        "locus": locus,
        "twins": twins,
        "encounters": records,
    }


def archive_cut(key, tick, site, channel):
    """Use the prior archived frame, without mutating the session or evidence."""
    from .encounters import board
    from .evidence import index, read
    from .exterior import medium

    name, r = index()[key]
    h = read(name, r)
    z = h[3]
    require(
        1 <= tick < len(z) and 0 <= site < r["n"] ** 2 and 0 <= channel < z.shape[-1],
        "receiver or tick",
    )
    csr, st = (
        board(r["buffered"], r["n"])
        if name == "pairs"
        else audit(medium(r["n"], **r["params"]))
    )
    require(csr.csr_sha256 == r["csr"], "recorded CSR")
    row = site * z.shape[-1] + channel
    before = z[tick - 1].ravel()
    lo, hi = map(int, csr.row_off[row : row + 2])
    terms = []
    for j in range(lo, hi):
        factors = list(map(int, law.edge_factors(csr.edges, j)))
        product = float(np.prod(before[factors]))
        terms.append(
            {
                "edge": j - lo,
                "sources": factors,
                "signal": product * st.sm_f64[j],
                "load": abs(product) * st.m_f64[j],
            }
        )
    terms.sort(key=lambda a: -a["load"])
    require(terms, "empty receiver")
    result = inspect(st, before, row, [terms[0]["edge"]], min(8, len(z) - tick))
    require(abs(result["base"] - z[tick].flat[row]) < 1e-12, "replay drift")
    result["terms"] = terms
    result["onsets"] = []
    residual = abs(h[3] - (h[0] + h[1] - h[2])).reshape(len(z), -1)
    for threshold in (0, 0.001, 0.1):
        changed = np.flatnonzero(residual[:, row] > threshold)
        result["onsets"].append(int(changed[0]) if len(changed) else None)
    return result
