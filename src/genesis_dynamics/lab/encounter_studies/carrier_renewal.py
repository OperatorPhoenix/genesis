"""Unforced carrier depletion, return and downstream transfer in the five-stage circuit."""

from types import FunctionType

import numpy as np

from .wavework import (
    R,
    Reciprocal,
    U,
    average,
    contrast,
    energy,
    law,
    put,
    require,
    section,
    write,
)

shape = (8, 4, 4)
r = 0.01


def setup():
    g = Reciprocal()
    spec = law.HomogeneousLatticeSpec(
        shape=shape,
        terms=tuple(g.terms),
        config=law.ArcheConfig.relaxed(n_species=g.n),
        n_species=g.n,
        name="carrier_renewal",
    )
    csr = spec.compile()
    audit = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    require(audit["passed"], "reciprocal graph")
    return (
        g,
        law.FastCSRStepperF64(csr),
        {"sha": csr.csr_sha256, "audit": audit, "species": g.n, "terms": len(g.terms)},
    )


def trial(g, step, pattern, start):
    stages = FunctionType(section.__code__, dict(section.__globals__, SH=shape))
    x, y, z = np.indices(shape)
    initial = r * (-1.0) ** y * np.asarray(pattern)[x] * (z % 2 == 0)
    state = np.zeros((*shape, 6))
    state[..., 0] = initial if start == 0 else -initial
    if start == -2:
        state[..., 3] = -average(initial)
    zero = np.full((*shape, g.n), U)
    zero[..., :8] += R * np.array([1, -1] * 4)
    raw = zero.copy()
    put(raw, g.banks[0], state)
    rows = []
    peak = 0.0
    bottom = raw.min()
    for n in range(start, 183):
        cur = contrast(raw, g.banks[0], 6)
        rows.append(
            [
                n,
                *cur[0, 0, 0, [0, 3]],
                *cur[0, 0, 1, [0, 3]],
                np.max(abs(cur[..., 2])),
                energy(cur)["total"],
            ]
        )
        if n == 182:
            break
        for h, stage in enumerate(stages(state)):
            wanted = zero.copy()
            put(wanted, g.banks[(h + 1) % 5], stage)
            raw = step.step(raw.ravel()).reshape(raw.shape)
            bottom = min(bottom, raw.min())
            peak = max(peak, np.max(abs(raw - wanted)))
        state = stage
    print(start, pattern, peak, bottom, rows[-1][-1])
    require(peak < 1e-10 and bottom > 0, "raw matching")
    return {
        "start": start,
        "pattern": pattern,
        "peak": peak,
        "minimum": bottom,
        "records": rows,
    }


def main():
    g, step, info = setup()
    A = [0, 1, 0, -1, 0, -1, 0, 1]
    B = np.roll(A, 2).tolist()
    require(
        np.array_equal(np.abs(A), np.abs(B))
        and np.allclose(abs(np.fft.fft(A)), abs(np.fft.fft(B))),
        "launch match",
    )
    rows = [trial(g, step, p, s) for s in (0, -2) for p in (A, B)]
    for j, row in enumerate(rows):
        rec = np.asarray(row["records"])

        def get(n, rec=rec, row=row):
            return rec[n - row["start"], 1:5]

        require(
            np.max(abs(get(0))) < 1e-12 and np.max(abs(get(row["start"])[2:])) < 1e-12,
            "local vacancy",
        )
        if j % 2:
            require(np.max(abs(rec[:, 1:5])) < 1e-10, "odd reflection")
        else:
            require(
                abs(get(1)[0] - r / 4) < 1e-12 and abs(get(2)[2] - r / 8) < 1e-12,
                "relay",
            )
            if row["start"] == -2:
                require(abs(get(-2)[1] + r / 4) < 1e-12, "prior presence")
            print([(n, get(n) / r) for n in (176, 177, 178)])
    write(
        "carrier_renewal",
        {
            "graph": info,
            "rows": rows,
            "r": r,
            "shape": shape,
            "columns": [
                "section",
                "relay",
                "relay_lag",
                "receiver",
                "receiver_lag",
                "max_abs_F",
                "energy",
            ],
            "scope": "Side-two transverse build refused duplicate tuple under wrapping. Period-two lift. Same 112-species relaxed graph, five native ticks per section. Index n=0 marks both local carrier pairs empty. Start -2 uses lag -P initial and current -initial; start 0 uses zero lag and matched site powers. Same spatial spectra within each pair. One branch of free carrier evolution, no scalar exchange or autonomous detector.",
        },
    )


if __name__ == "__main__":
    main()
