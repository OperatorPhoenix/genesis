"""Native four-tick exchange controlled by initial persistent signed coordinates."""

import numpy as np

from .mobile_marker import (
    AMP,
    BAR,
    SH,
    C,
    L,
    O,
    P,
    T,
    V,
    exterior,
    law,
    read,
    require,
    write,
)

ELL = L / 2
TAU = float(T)
BASE = 16 / 11
BETA = 1 - BASE / 8 - TAU
H = (BETA + np.sqrt(BETA**2 - BASE * TAU / 2)) / 2
U = (8 - BASE / H) / 60
R = (U + TAU) / 3
A, B, D, G, REF = 0, 29, 58, 88, 118
CTRL = 2 * (REF + 3)
N = CTRL + 2
X = (2, 0, 0)
Y = (0, 2, 0)


def build():
    rows = [[] for _ in range(REF + 3)]
    for i, j in P:
        a, b = BAR[i], BAR[j]
        dest = B + P.index(tuple(sorted((a, b))))
        d = tuple(int(v) for v in -V[i] - V[j])
        for src, (k, l) in enumerate(P):
            det = int(C[i, k] * C[j, l] - C[i, l] * C[j, k])
            if det:
                rows[dest].append((src, det // 4 * (1 if a < b else -1), d, 0))
    rows[B + 28] = [(A + 28, 4, O, 0)]
    for j in range(29):
        rows[D + j] = [(B + j, 4, O, 0)]
        rows[G + j] = [(D + j, 4, O, 0)]
    for j, l in enumerate(ELL):
        rows[A + j] = [(G + j, 4, O, 0)]
        if l:
            rows[D + 29].append((B + j, int(4 * l), O, 0))
            rows[A + j].append((G + 29, int(4 * l), O, 0))
    rows[G + 29] = [
        (D + 28, 2, O, 0),
        (D + 29, -2, O, 0),
        (D + 28, -2, O, 1),
        (D + 29, 2, O, 1),
    ]
    rows[A + 28] = [(G + 29, 4, O, 0), (G + 28, -4, O, 0)]
    terms = [law.StencilTerm(1, 8, (O,), h, (h,)) for h in (CTRL, CTRL + 1)]
    for i, row in enumerate(rows):
        for rail in (0, 1):

            def add(src, m, sign, d=O, flag=0, dest=2 * i + rail):
                for b in (0, 1):
                    terms.append(
                        law.StencilTerm(
                            sign * (-1) ** b,
                            m,
                            (d, O),
                            dest,
                            (2 * src + b, CTRL + flag),
                        )
                    )

            add(REF, 8, 1)
            add(REF + 1, 4, 1)
            add(REF + 2, 4, (-1) ** rail if i >= REF else 0)
            load = 14
            for src, w, d, flag in row:
                load -= abs(w)
                add(src, abs(w), (-1) ** rail * (1 if w > 0 else -1), d, flag)
            for src in range(REF):
                if load <= 0:
                    break
                if all(parent != src for parent, *_ in row):
                    add(src, min(8, load), 0)
                    load -= min(8, load)
            require(load == 0, "budget")
    spec = law.HomogeneousLatticeSpec(
        shape=SH,
        terms=tuple(terms),
        config=law.ArcheConfig.relaxed(n_species=N),
        n_species=N,
        name="flag_exchange",
    )
    csr = spec.compile()
    audit = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    require(audit["passed"], "strict audit")
    return law.FastCSRStepperF64(csr), {
        "sha": csr.csr_sha256,
        "audit": audit,
        "terms": len(terms),
    }


def trial(step, kind, site, active):
    z = np.zeros((*SH, 28))
    p = np.zeros(SH)
    if kind == "p":
        p[site] = 1
    if kind == "edge":
        z[site] = ELL
    mask = np.zeros(SH, bool)
    for j in active:
        mask[j] = True
    raw = np.full((*SH, N), U)
    raw[..., CTRL] = H
    raw[..., CTRL + 1] = np.where(mask, -H, H)
    pairs = raw[..., :CTRL].reshape((*SH, REF + 3, 2))
    pairs[..., REF:, :] += R * np.array([1, -1])
    pairs[..., :28, :] += AMP * z[..., None] * [1, -1]
    pairs[..., 28, :] += AMP * p[..., None] * [1, -1]
    q0 = read(z)
    stock = (p * p).sum() + (z * z).sum()
    total = np.zeros(SH)
    records = []
    for t in range(9):
        pairs = raw[..., :CTRL].reshape((*SH, REF + 3, 2))
        state = (pairs[..., 0] - pairs[..., 1]) / (2 * AMP)
        field = state[..., :28]
        port = state[..., 28]
        q = read(field)
        err = max(
            abs(field - z).max(), abs(port - p).max(), abs(state[..., B:REF]).max()
        )
        balance = abs(q - q0 - (np.roll(total, 1, 0) - total) / 2).max()
        nz = (field**2).sum()
        npower = (port**2).sum()
        require(max(err, balance, abs(nz + npower - stock)) < 1e-10, "section")
        rec = {
            "t": 4 * t,
            "err": err,
            "balance": balance,
            "field": nz,
            "port": npower,
            "p": [port[j] for j in (O, X, Y)],
            "q": [q[j] for j in (O, X, Y)],
            "q_axis": q[:, 0, 0].tolist(),
            "q_peak": abs(q).max(),
            "cumulative": [total[j] for j in (O, X, Y)],
        }
        records.append(rec)
        if t == 8:
            break
        w = exterior(z)
        a = w @ ELL
        b = np.where(mask, p - a, 0.0)
        z = w + b[..., None] * ELL
        p = b - p
        for phase in range(4):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            pairs = raw[..., :CTRL].reshape((*SH, REF + 3, 2))
            require(
                pairs.min() > 0
                and max(
                    abs(pairs.mean(-1) - U).max(),
                    abs((pairs[..., REF:, 0] - pairs[..., REF:, 1]) / 2 - R).max(),
                    abs(raw[..., CTRL] - H).max(),
                    abs(raw[..., CTRL + 1] - np.where(mask, -H, H)).max(),
                )
                < 1e-12,
                "background",
            )
            if phase == 2:
                actual = (pairs[..., G + 29, 0] - pairs[..., G + 29, 1]) / (2 * AMP)
                require(abs(actual - b).max() < 1e-10, "signed gate")
                total += actual
                rec.update(
                    a=[a[j] for j in (O, X, Y)],
                    b=[actual[j] for j in (O, X, Y)],
                    b_err=abs(actual - b).max(),
                )
    return records


def main():
    step, data = build()
    print(data, flush=True)
    runs = {}
    for label, kind, site in [
        ("blank", "blank", O),
        ("port", "p", O),
        ("center", "edge", O),
        ("x", "edge", X),
        ("y", "edge", Y),
    ]:
        for flags, active in [
            ("off", []),
            ("origin", [O]),
            ("both", [O, site if site != O else X]),
        ]:
            key = label + "_" + flags
            rows = trial(step, kind, site, active)
            runs[key] = rows
            print(
                key,
                max(r["err"] for r in rows),
                [round(r["b"][0], 6) for r in rows[:-1]],
                flush=True,
            )
    write(
        "flag_exchange",
        dict(
            **data,
            H=H,
            U=U,
            R=R,
            amp=AMP,
            shape=SH,
            runs=runs,
            scope="Periodic 5 cubed. Probe order origin, +2x, +2y. Both activates origin and launch site, or +2x for central starts. t in native ticks. b measured at t+3, a predicted from analytic recurrence. Charge cumulative up to t. Contrasts divided by .001. Stocks divided by .001 squared.",
        ),
    )


if __name__ == "__main__":
    main()
