"""Uninterrupted native focus to triangle through tick 17, with separate rational oracle."""

from fractions import Fraction as F
from itertools import product

import numpy as np

from .contender import RW, H, R, U, W, circuit
from .detector_arms import DIRS, SITES, add, norm2, reflect, walk
from .triggerport import EDGES, contrast, law, require, write

BOX = (5, 5, 7)
TAU = F(1, 2**20)
C = F(16, 11)
O = (0, 0, 0)


def build():
    g = circuit()
    base = g.take(3)
    for i, j in product(range(3), repeat=2):
        g.tap(base + i, 1 if i == j else -1, (base + j,))
    g.tap(base, 1, (g.h,))
    spec = law.HomogeneousLatticeSpec(
        shape=BOX,
        terms=tuple(g.terms),
        config=law.ArcheConfig.relaxed(n_species=g.n),
        n_species=g.n,
        name="triad_chain",
    )
    csr = spec.compile()
    audit = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    require(audit["passed"], "native graph")
    raw = np.full((*BOX, g.n), U)
    raw[..., g.ref : g.ref + 8] += R * np.array([1, -1] * 4)
    raw[..., g.high : g.high + 8] = H
    raw[..., g.aux : base] = W + RW * np.array([1, -1] * 3)
    raw[..., g.h : g.h + 6] = 0
    raw[..., g.y : g.y + 18 : 3] = 0
    mask = np.full(BOX, 6)
    for x, d in zip(SITES, DIRS, strict=True):
        mask[x] = d
    raw[..., g.x] = H * (mask[..., None] == np.arange(7))[..., None]
    raw[..., base:] = 0
    return (
        g,
        raw,
        law.FastCSRStepperF64(csr),
        {"sha": csr.csr_sha256, "audit": audit, "shape": BOX, "species": g.n},
    )


def oracle(h, sign):
    # Independent signed unary triangle with h supplied by exact open incidence.
    rows = [[(1 if i == j else -1, 1, (j,)) for j in range(3)] for i in range(3)] + [[]]
    rows[0].append((1, 1, (3,)))
    csr = law.compile_incoming_to_csr(4, rows)
    require(law.ConstraintAuditor.audit(csr, strict=True)["passed"], "canonical scalar")
    lo = [F(2 * sign, 5)] * 2 + [F(), F()]
    hi = lo.copy()
    grid = 1 << 224
    answer = []
    for t in range(18):
        lo[3] = hi[3] = h if t == 15 else F()
        answer.append([[str(x) for x in r[:3]] for r in [lo, hi]])

        # Signed unary response is monotone in each signed input separately.
        def bound(up, lo=lo, hi=hi):
            y = []
            for i in range(3):
                p = [(hi if up == (i == j) else lo)[j] for j in range(3)] + [lo[3]]
                v = law.step_exact_fraction(csr, p)[i]
                y.append(F(-((-v * grid) // 1) if up else v * grid // 1, grid))
            return y + [F()]

        lo, hi = bound(False), bound(True)
    return answer


def run(g, initial, step, v, eps, l, r, sign):
    raw = initial.copy()
    raw[O][-3:] = [sign * 0.4, sign * 0.4, 0]
    z = np.zeros((*BOX, 28))
    for arm, s in [(v, l), (reflect(v), r)]:
        for x, a in arm.items():
            z[x] += s * a * eps / np.sqrt(5)
    b = g.banks[0]
    raw[..., b : b + 56 : 2] += z
    raw[..., b + 1 : b + 56 : 2] -= z
    a2 = F(str(eps)) ** 2 * (14 * (l + r)) ** 2 / (256**2 * 5)
    h = max(F(), 16 * a2 / (C + 32 * F(6, 55) ** 2) - TAU)
    exact = oracle(h, sign)
    traj = []
    hits = []
    inc = []
    for t in range(18):
        if t:
            raw = step.step(raw.ravel()).reshape(raw.shape)
        hs = raw[..., g.h : g.h + 6]
        hits.extend([[t, *idx, hs[tuple(idx)]] for idx in np.argwhere(hs > 0)])
        traj.append(raw[O][-3:].tolist())
        if t in (4, 14):
            inc.append(
                [
                    contrast(raw[x], g.gated[4], 12)[2 * d]
                    for x, d in zip(SITES, DIRS, strict=True)
                ]
            )
    error = np.max(
        abs(np.array(traj) - np.array([[float(F(v)) for v in e[0]] for e in exact]))
    )
    d = np.array(traj)[:, 0] - np.array(traj)[:, 1]
    print(eps, l, r, sign, hits, d[16:], error, flush=True)
    return {
        "eps": eps,
        "arms": [l, r],
        "sign": sign,
        "stock": np.sum(z * z),
        "incidence": inc,
        "hits": hits,
        "h15": str(h),
        "trajectory": traj,
        "oracle": exact,
        "error": error,
        "d": d.tolist(),
    }


def main():
    u = {(1, 0, 2): np.eye(28)[9] - np.eye(28)[10]}
    v = add(walk(u), walk(u, True), -1)
    w = walk(v)
    inc = [
        [
            field.get(x, np.zeros(28)) @ EDGES[d]
            for x, d in zip(SITES, DIRS, strict=True)
        ]
        for field in (w, walk(w))
    ]
    require(
        norm2(v) == 2.5 and (np.array(inc) * 256).tolist() == [[0] * 4, [14, 2, 2, -2]],
        "open oracle",
    )
    g, initial, step, info = build()
    runs = [
        run(g, initial, step, v, eps, l, r, l)
        for eps, l, r in product([0.008, 0.009], [1, -1], [1, -1])
    ]
    write(
        "triad_chain",
        dict(
            **info,
            upper=inc,
            runs=runs,
            scope="Native binary64 t0 to 17. Three extra rows per cell, local +x h into x. Triangle seeded at origin only, sign matched to upper arm; compare fixed upper and reversed lower. Canonical rational triangle separate. No late latching or repeated use tested.",
        ),
    )


if __name__ == "__main__":
    main()
