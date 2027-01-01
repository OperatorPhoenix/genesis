"""Receiver budgets for archived graph modes. Diagnostics, never pruning."""

from itertools import combinations

import numpy as np

from ..kernel import law
from ..relationships import evolve, owner
from ..runtime import require
from .audit import write
from .screen import OUT


def orbit_floor(n, receiver_labels, foreign_labels):
    """Fixed row, equivariant labels, proper nonempty foreign support of ONE term."""
    m = n - receiver_labels
    if not 0 < foreign_labels < m:
        raise ValueError("orbit test needs a nonempty proper subset")
    return 1 + foreign_labels * (m - foreign_labels)


def triad(n):
    ids = {k: i for i, k in enumerate(combinations(range(n), 2))}
    rows = []
    for (i, j), e in ids.items():
        terms = [(1, 5, (e, e))]
        for k in range(n):
            if k in (i, j):
                continue
            a, b = [ids[tuple(sorted((u, k)))] for u in (i, j)]
            terms.extend([(1, 1, (a, b)), (0, 2, (a, a, e)), (0, 2, (b, b, e))])
        rows.append(terms)
    return ids, rows


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    for d in (1, 2):
        for n in (64 + d, 65 + d):
            for s in range(1, 7):
                a = set(range(s))
                supports = {frozenset(a)} | {
                    frozenset((a - {i}) | {j}) for i in a for j in range(s, n - d)
                }
                require(
                    len(supports) == orbit_floor(n, d, s) >= n - d, "swap witnesses"
                )
    mod = owner()
    from geodesic_campaign.relational.arc5b_criticality_gravity import (
        part1_wta_criticality_dimension as wta,
    )

    logs = []
    for mode, sizes in (("triad", (12, 23, 24, 28, 48)), ("source", (12, 65, 66))):
        for n in sizes:
            if mode == "triad":
                ids, rows = triad(n)
                width = 1 + 3 * (n - 2)
            else:
                spec = wta.build_canonical_wta_csr(n)
                rows = spec.incoming
                ids = {
                    (i, j): i * (n - 1) + j - int(j > i)
                    for i in range(n)
                    for j in range(n)
                    if i != j
                }
                width = n - 1
                for (i, j), e in ids.items():
                    require(
                        set(rows[e])
                        == {
                            (int(k == j), 4 if k == j else 5, (ids[i, k],))
                            for k in range(n)
                            if k != i
                        },
                        "separate stars",
                    )
            raw = law.compile_incoming_to_csr(len(ids), rows)
            require(np.all(np.diff(raw.row_off) == width), "width")
            report = law.ConstraintAuditor.audit(raw, strict=False)
            failures = {v["code"] for v in report["violations"]}
            require(
                failures == ({"DEG-IN-CAP"} if width > 64 else set()), str(failures)
            )
            csr = (
                raw
                if width <= 64
                else law.compile_incoming_to_csr(
                    len(ids), rows, config=law.ArcheConfig.relaxed(deg_in_max=width)
                )
            )
            law.ConstraintAuditor.audit(csr)
            st = law.FastCSRStepperF64(csr)
            rng = np.random.default_rng(90210)
            indices = tuple(np.array(list(ids)).T)
            residuals = []
            for kind in ("zero", "sparse", "dense"):
                z = np.zeros((n, n))
                if kind == "dense":
                    z[indices] = rng.uniform(0.1, 0.9, len(ids))
                if kind == "sparse":
                    z[0, 2] = z[1, 2] = 0.5
                if mode == "triad":
                    z += z.T.copy()
                ref = evolve(z, mod) if mode == "triad" else wta.step_wta_matrix(z)
                residual = float(abs(st.step(z[indices]) - ref[indices]).max())
                require(residual < 1e-13, "matrix parity")
                residuals.append(residual)
            logs.append(
                {
                    "mode": mode,
                    "n": n,
                    "width": width,
                    "canonical": not failures,
                    "residuals": residuals,
                    "csr": csr.csr_sha256,
                }
            )
            print(mode, n, width, failures, flush=True)
    write("geometry_scope", logs)


if __name__ == "__main__":
    run()
