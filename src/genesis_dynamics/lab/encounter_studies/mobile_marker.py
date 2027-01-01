"""A supplied marker driving a damped pair field. All measured states use native CSR."""

import itertools
from collections import Counter
from fractions import Fraction

import numpy as np

from .allways import BAR, T, law, require, write
from .allways_wedge import SH, C, I, J, P, V
from .wedge_charge import E, read

U = (16 - Fraction(16, 11)) / 116
R = (U + T) / 3
AMP = 0.001
N = 76
O = (0, 0, 0)
SLOT = np.eye(8)[0] - np.eye(8)[6]
L = (SLOT[J] - SLOT[I]) / 2
TICKS = 72


def build():
    rows = [Counter() for _ in range(38)]
    for i, j in P:
        a, b = BAR[i], BAR[j]
        dest = P.index(tuple(sorted((a, b))))
        d = tuple(int(v) for v in -V[i] - V[j])
        for src, (k, l) in enumerate(P):
            det = int(C[i, k] * C[j, l] - C[i, l] * C[j, k])
            require(det % 4 == 0, "quarter minors")
            if det:
                rows[dest][d, src] += det // 4 * (1 if a < b else -1)
        rows[dest][O, dest] += 4
        if L[dest]:
            rows[dest][O, 33] += int(8 * L[dest])
    for i in range(6):
        rows[28 + (i + 1) % 6][((-1, 0, 0) if i == 5 else O), 28 + i] = 8
    terms = []
    loads = []
    for idx, row in enumerate(rows):
        used = sum(map(abs, row.values()))
        loads.append(used)
        require(used <= 26 and all(abs(w) <= 8 for w in row.values()), "coalesced taps")
        for rail in (0, 1):

            def add(d, j, m, s, dest=2 * idx + rail):
                for member in (0, 1):
                    terms.append(
                        law.StencilTerm(
                            s * (-1) ** member, m, (d,), dest, (2 * j + member,)
                        )
                    )

            for src in range(34, 38):
                add(O, src, 8, 1 if src < 37 else (-1) ** rail if idx >= 34 else 0)
            for (d, j), v in row.items():
                if v:
                    add(d, j, abs(v), (-1) ** rail * (1 if v > 0 else -1))
            left = 26 - used
            for j in range(34):
                if not left:
                    break
                if (O, j) not in row:
                    add(O, j, min(left, 8), 0)
                    left -= min(left, 8)
            require(left == 0, "shunt completion")
    spec = law.HomogeneousLatticeSpec(
        shape=SH,
        terms=tuple(terms),
        config=law.ArcheConfig.relaxed(n_species=N),
        n_species=N,
        name="mobile_marker",
    )
    csr = spec.compile()
    audit = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    require(audit["passed"], "native audit")
    return law.FastCSRStepperF64(csr), {
        "sha": csr.csr_sha256,
        "audit": audit,
        "loads": loads,
        "terms": len(terms),
    }


def exterior(z):
    # Transform both slots of the antisymmetric matrix, without enumerating minors.
    arr = np.zeros((*SH, 8, 8))
    arr[..., I, J] = z
    arr[..., J, I] = -z
    coin = 2 * np.outer(E, E) - np.eye(8)
    b = coin @ arr @ coin.T
    out = np.empty_like(z)
    for index, (i, j) in enumerate(P):
        a, c = BAR[i], BAR[j]
        out[..., index] = np.roll(b[..., a, c], V[a] + V[c], (0, 1, 2))
    return out


def advance(z, p):
    v = (z + exterior(z)) / 2
    injection = p[..., 5, None] * L
    nextp = np.roll(p, 1, -1)
    nextp[..., 0] = np.roll(p[..., 5], 1, 0)
    return v, injection, nextp


def trial(step, name):
    z = np.zeros((*SH, 28))
    p = np.zeros((*SH, 6))
    target = np.zeros(SH)
    target[0, 0, 0] = -1
    target[2, 0, 0] = 1
    phase = 3 if name == "phase3" else 0
    if name == "point":
        z[1, 2, 0] = L
    elif name != "marker_only":
        z[:2, 0, 0] = L
    if name not in ("no_marker", "point"):
        p[..., phase] = np.roll(target, int(name == "offset"), 0)
    q0 = read(z)
    mismatch = q0 - p.sum(-1)
    if name == "matched":
        require(np.array_equal(q0, target), "string sign")
    x = np.full((*SH, 38, 2), float(U))
    x[..., 34:, :] += float(R) * np.array([1, -1])
    x[..., :34, :] += AMP * np.concatenate((z, p), axis=-1)[..., None] * [1, -1]
    frames = []
    for t in range(TICKS + 1):
        state = (x[..., 0] - x[..., 1]) / (2 * AMP)
        field, marker = state[..., :28], state[..., 28:34]
        q = read(field)
        mark = marker.sum(-1)
        wanted = np.roll(target, (t + phase) // 6, 0)
        err = max(abs(field - z).max(), abs(marker - p).max())
        defect = abs(q - mark - mismatch).max()
        mean = abs(x.mean(-1) - float(U)).max()
        ref = abs(AMP * state[..., 34:] - float(R)).max()
        require(
            max(err, defect) < 1e-10 and max(mean, ref) < 1e-12 and x.min() > 0,
            "guard and replay",
        )
        if name in ("matched", "phase3"):
            require(abs(q - wanted).max() < 1e-10, "translated dipole")
        rec = {
            "t": t,
            "err": err,
            "defect": defect,
            "tracking": abs(q - mark).max(),
            "target_error": abs(q - wanted).max(),
            "mean": mean,
            "ref": ref,
            "low": x.min(),
            "field_stock": (field**2).sum(),
            "marker_stock": (marker**2).sum(),
            "charge_stock": (q * q).sum(),
            "axis": q[:, 2 if name == "point" else 0, 0].tolist(),
            "marker_axis": mark[:, 0, 0].tolist(),
        }
        frames.append(rec)
        if t == TICKS:
            break
        v, h, p = advance(z, p)
        loss = ((z - v) ** 2).sum()
        added = (h * h).sum()
        cross = 2 * (v * h).sum()
        rec.update(loss=loss, injected=added, interference=cross)
        z = v + h
        x = step.step(x.ravel()).reshape(x.shape)
    balance = max(
        abs(
            b["field_stock"]
            - a["field_stock"]
            + a["loss"]
            - a["injected"]
            - a["interference"]
        )
        for a, b in itertools.pairwise(frames)
    )
    require(balance < 1e-10, "stock balance")
    return {
        "frames": frames,
        "balance": balance,
        "loss": sum(r["loss"] for r in frames[:-1]),
        "injected": sum(r["injected"] for r in frames[:-1]),
        "interference": sum(r["interference"] for r in frames[:-1]),
    }


def main():
    require(Fraction(16, 11) + 116 * U == 16 and 3 * R == U + T, "reference")
    step, data = build()
    print(data)
    runs = {}
    for name in ("matched", "phase3", "offset", "no_marker", "point", "marker_only"):
        run = trial(step, name)
        runs[name] = run
        r = run["frames"]
        print(
            name,
            max(x["err"] for x in r),
            max(x["tracking"] for x in r),
            r[-1]["field_stock"],
            run["loss"],
            run["injected"],
            run["interference"],
        )
    write(
        "mobile_marker",
        dict(
            **data,
            amp=AMP,
            U=str(U),
            R=str(R),
            tau=str(T),
            shape=SH,
            runs=runs,
            scope="Periodic 5 cubed. All charges, markers, field errors in amplitude units, stocks in amplitude squared. Means, reference errors and positivity raw. Step losses and signed cross terms computed by independent recurrence, compared with CSR stock. Phase3 starts p3. Offset moves p0 one site right. Point uses a single L at (1,2,0). No external edits.",
        ),
    )


if __name__ == "__main__":
    main()
