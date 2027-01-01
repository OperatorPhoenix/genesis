"""Supplied clock schedules, with separate measurements of internal recurrences."""

from fractions import Fraction as Q

import numpy as np

from .kernel import law
from .runtime import require
from .worlds import audit


def scheduled(rows, z, schedule):
    """Each tick is a list of successive synchronous groups of (coordinate,rate)."""
    from arche_dynamics.phase_and_semiconjugacy import leaky_step_exact
    from arche_dynamics.schema import csr_to_exact_incoming

    csr, _ = audit(law.GeneralHypergraphSpec.from_incoming(len(rows), rows))
    inc = csr_to_exact_incoming(csr)
    require(
        len(z) == len(rows)
        and all(abs(x) <= 1 for x in z)
        and sum(map(len, schedule)) <= 24,
        "bounded schedule",
    )
    z = list(map(Q, z))
    history = [z]
    events = []
    for tick, groups in enumerate(schedule):
        for group in groups:
            rates = [Q(0)] * len(z)
            for i, r in group:
                require(
                    0 <= i < len(z) and rates[i] == 0 and 0 < Q(r) <= 1,
                    "duplicate or bad clock",
                )
                rates[i] = Q(r)
            require(max(rates) > 0, "empty event")
            z = leaky_step_exact(inc, z, rates)
            require(
                all(x.denominator.bit_length() < 20000 for x in z), "rational budget"
            )
            events.append([tick, rates, z])
        history.append(z)
    return {
        "rows": rows,
        "csr": csr.csr_sha256,
        "schedule": schedule,
        "history": history,
        "events": events,
    }


def verify():
    from .bench import owners

    owners()
    from arche_dynamics import phase_and_semiconjugacy as p
    from arche_dynamics.schema import CircuitTerm

    z = [Q(1, 2), Q(1, 4)]
    a, b = [(0, 1)], [(1, 1)]
    comparisons = []
    for i in (1, 0):
        rows = [[(1, 4, (0,))], [(1, 4, (i,))]]
        runs = [scheduled(rows, z, [order] * 2) for order in ([a, b], [b, a], [a + b])]
        same = len({tuple(r["history"][-1]) for r in runs}) == 1
        require(same == (i == 1), "commutation")
        comparisons.append({"runs": runs, "same": same})
    bank = lambda n: [[CircuitTerm(1, 4, (j,))] for j in range(n)]
    span = p.verify_multirate_equitable_span_exact(
        bank(2), [0, 0], bank(3), [0] * 3, bank(1), [Q(1, 2)], z[:1], ticks=5
    )
    latch = []
    for rate in (Q(1), Q(1, 2), Q(1, 4)):
        args = (Q(8), Q(16, 11), Q(1, 2**20), rate, Q(1, 8), 6)
        exact = p.rollout_multirate_latch_exact(*args)
        single = p.rollout_multirate_latch_f32(*args)
        require(abs(np.array(exact, float) - single).max() < 1e-6, "precision")
        latch.append({"rate": rate, "exact": exact, "f32": single})
    # Two half leaks are not a full update. A pending buffer and phase do refine it.
    rows = [[(1, 4, (0,))]]
    full = scheduled(rows, z[:1], [[a]])
    half = scheduled(rows, z[:1], [[[(0, Q(1, 2))]]] * 2)
    require(full["history"][-1] != half["history"][-1], "subdivision")
    refine = scheduled([[(1, 4, (1,))], [(1, 4, (0,))]], z, [[b], [a]])
    require(
        refine["history"][0][0] == refine["history"][1][0] != refine["history"][2][0],
        "phase collision",
    )
    # Sample-and-hold copies the computed value on the next microtick.
    block = []
    x = z[0]
    for _ in range(3):
        pending = scheduled(rows, [x], [[a]])["history"][-1][0]
        block.extend([(x, 0, None), (x, 1, pending)])
        x = pending
    reference = scheduled(rows, z[:1], [[a]] * 3)
    require(
        [r[0] for r in block[::2]] + [x] == [v[0] for v in reference["history"]],
        "observer time",
    )
    from .momentum import build, read, seed

    _, st = build()
    observed = []
    for stimulus in ("pulse", "negative", "none"):
        x = seed(stimulus=stimulus)
        states = []
        for t in range(128):
            if t >= 5:
                states.append(read(x)["mask"])
            x = st.step(x.ravel()).reshape(x.shape)
        period = next(k for k in range(1, 61) if states[:-k] == states[k:])
        observed.append(
            {
                "stimulus": stimulus,
                "period": period,
                "masks": states,
                "csr": st.csr.csr_sha256,
            }
        )
    return {
        "pairs": comparisons,
        "latch": latch,
        "span": span,
        "failed_refinement": [full, half],
        "phase": refine,
        "buffer": block,
        "observed": observed,
    }
