"""Exact positive boxes and a separate signed-roller row certificate."""

from fractions import Fraction as Q
from itertools import product

import numpy as np

from .checks import control
from .encounters import board, place
from .kernel import law
from .runtime import require
from .worlds import audit


def positive_box(rows, lo, hi):
    from theia_dynamics import topology_solver as ts
    from theia_dynamics.causal_safety import compute_reachable_box_tube_2traj

    require(
        len(rows) == len(lo) == len(hi)
        and all(0 <= l <= u < 1 for l, u in zip(lo, hi)),
        "domain",
    )
    require(
        all(s in (0, 1) for row in rows for s, _, _ in row),
        "positive-cone method refused signed term",
    )
    inc = [[ts.Term(s, m, tuple(ids)) for s, m, ids in row] for row in rows]
    box = ts.certify_trapping_box_exact(inc, [Q(0)] * len(rows), lo, hi)
    tube = compute_reachable_box_tube_2traj(inc, z_lo=lo, z_hi=hi, horizon_steps=3)
    # Only the exact box decision certifies invariance. The owner tube table rounds for display.
    return {
        "certified": box["holds"],
        "violations": box["n_violations"],
        "mode": tube["mode"],
        "rounded_upper": tube["tube_hi"],
    }


def roller_certificate():
    from theia_dynamics.topology_solver import isolate_roots_exact

    csr, st = board(False, 12)
    require(
        np.all(np.diff(csr.row_off) == 52)
        and np.all(st.m_f64 == 8)
        and np.all(st.j2 >= 0),
        "stencil",
    )
    c = Q(16, 11)
    tau = Q(1, 2**20)
    roots = isolate_roots_exact(
        [tau * c, c, 0, 16 * (tau - 1), 16], Q(88, 100), Q(89, 100)
    )
    require(len(roots) == 1, "sustained root")
    rows = []
    for heading, q, k in product(range(5), (-1, 1), range(4)):
        z = np.sign(place(12, False, (-1, -1, heading), q, k)).astype(int)
        dy, dx = ((0, 0), (0, 1), (1, 0), (0, -1), (-1, 0))[heading]
        expected = np.roll(z[..., [1, 0]] * [-1, 1], (dy, dx), (0, 1)).ravel()
        v = z.ravel()
        prod = v[st.j0] * v[st.j1] * v[st.j2]
        s = np.add.reduceat(
            np.sign(st.sm_f64).astype(int) * prod, csr.row_off[:-1].astype(int)
        )
        d = np.add.reduceat(abs(prod), csr.row_off[:-1].astype(int))
        require(
            np.array_equal(s, 2 * expected) and np.all(d[s != 0] == 2), "orbit rows"
        )
        rows.append([heading, q, k, int(np.count_nonzero(s))])
    radius = Q(1, 10**9)
    kick = Q(1, 10**12)
    lower = c + 16 * Q(87, 100) ** 3
    contraction = 48 * c / lower**2
    noise = 2496 / lower
    require(
        1248 * (radius + kick) / c < tau
        and contraction < Q(486, 1000)
        and noise < 209
        and contraction * radius + noise * kick < radius,
        "tube",
    )
    return {
        "csr": csr.csr_sha256,
        "rows": rows,
        "root": [[str(x) for x in r] for r in roots],
        "contraction": str(contraction),
        "noise_gain": str(noise),
        "radius": str(radius),
        "kick": str(kick),
    }


def verify():
    from .bench import owners

    owners()
    from arche_dynamics.enclosures import Refusal, rational_enclosure

    from theia_dynamics.steering_calculus import (
        certify_perturbation_and_quantization_margin,
    )
    from theia_dynamics.topology_solver import latch_clique_roots_exact

    rows = [[(1, 8, (0, 0))]]
    lo, hi = Q(7, 10), Q(4, 5)
    good = positive_box(rows, [lo], [hi])
    bad = positive_box(rows, [Q(1, 10)], [Q(1, 5)])
    require(good["certified"] and not bad["certified"], "positive controls")
    refuse = []
    try:
        positive_box([[(-1, 8, (0, 0))]], [lo], [hi])
    except ValueError as e:
        refuse.append(str(e))
    try:
        rational_enclosure([1], [0, 1], -1, 1)
    except Refusal as e:
        refuse.append(str(e))
    require(len(refuse) == 2, "unsupported certificate accepted")
    tau = Q(1, 2**20)
    c = Q(16, 11)
    enclosure = rational_enclosure([-tau * c, 0, 8 * (1 - tau)], [c, 0, 8], lo, hi)
    require(
        enclosure.holds
        and enclosure.emitted["lo"] >= lo
        and enclosure.emitted["hi"] <= hi,
        "rational enclosure",
    )
    roots = {
        str(m): [[str(a), str(b)] for a, b in latch_clique_roots_exact(m, 1, 0, 1)]
        for m in range(1, 9)
    }
    require(not roots["5"] and len(roots["6"]) == 2, "latch transition")
    csr, _ = audit(law.GeneralHypergraphSpec.from_incoming(1, rows))
    margin = certify_perturbation_and_quantization_margin(
        8 * lo**2,
        law.step_exact_fraction(csr, [lo])[0],
        float(law.step_f32_csr(csr, np.array([lo], np.float32))[0]),
        Q(1, 2),
    )
    require(margin["f32_certified"], "margin")
    return {
        "positive": good,
        "escape": bad,
        "refusals": refuse,
        "roots": roots,
        "margin": margin,
        "roller": roller_certificate(),
        "forced": control(),
    }
