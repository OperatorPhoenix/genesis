"""Five native steps per section. Supplied one-hot signs select oriented edge swaps."""

import numpy as np

from .flag_exchange import (
    AMP,
    BAR,
    SH,
    C,
    H,
    O,
    P,
    R,
    U,
    V,
    exterior,
    law,
    read,
    require,
    write,
)
from .mobile_marker import I, J

B, D, G, F, REF = 29, 58, 93, 128, 159
CTRL = 2 * (REF + 3)
N = CTRL + 7
LABELS = np.eye(8)[:6] - np.eye(8)[6]
EDGES = (LABELS[:, J] - LABELS[:, I]) / 4
STEPS = 6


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
    rows[B + 28] = [(28, 4, O, 0)]
    for j in range(29):
        for dst, src in ((D, B), (G, D), (F, G)):
            rows[dst + j] = [(src + j, 4, O, 0)]
    for j in range(28):
        rows[j] = [(F + j, 4, O, 0)]
    for d, edge in enumerate(EDGES):
        for j, v in enumerate(edge):
            if v:
                rows[D + 29 + d].append((B + j, int(4 * v), O, 0))
                rows[F + j].append((G + 29 + d, int(4 * v), O, 0))
        rows[G + 29 + d] = [
            (D + 28, 2, O, 0),
            (D + 29 + d, -2, O, 0),
            (D + 28, -2, O, d + 1),
            (D + 29 + d, 2, O, d + 1),
        ]
        rows[F + 29 + d // 3].append((G + 29 + d, 4, O, 0))
    rows[28] = [(F + 29, 4, O, 0), (F + 30, 4, O, 0), (F + 28, -4, O, 0)]
    loads = [sum(abs(v) for _, v, _, _ in row) for row in rows]
    terms = [law.StencilTerm(1, 8, (O,), h, (h,)) for h in range(CTRL, N)]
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
            for src, w, d, flag in row:
                add(src, abs(w), (-1) ** rail * (1 if w > 0 else -1), d, flag)
            load = 14 - loads[i]
            for src in range(REF):
                if load <= 0:
                    break
                if all(parent != src for parent, *_ in row):
                    add(src, min(8, load), 0)
                    load -= min(8, load)
            require(load == 0, "absolute load")
    spec = law.HomogeneousLatticeSpec(
        shape=SH,
        terms=tuple(terms),
        config=law.ArcheConfig.relaxed(n_species=N),
        n_species=N,
        name="flag_selector",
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
        "loads": loads,
    }


def trial(step, mask, kind):
    active = mask[..., None] == np.arange(6)
    flags = np.full((*SH, 7), H)
    flags[..., 1:][active] = -H
    raw = np.full((*SH, N), U)
    raw[..., CTRL:] = flags
    pairs = raw[..., :CTRL].reshape((*SH, REF + 3, 2))
    pairs[..., REF:, :] += R * np.array([1, -1])
    p = np.zeros(SH)
    z = np.zeros((*SH, 28))
    if kind == "port":
        p[O] = 1
    if kind == "field":
        z[O] = EDGES[0]
    pairs[..., :28, :] += AMP * z[..., None] * [1, -1]
    pairs[..., 28, :] += AMP * p[..., None] * [1, -1]
    stock = np.sum(z * z) + np.sum(p * p)
    expected = read(z)
    records = []
    env = 0.0
    for t in range(STEPS + 1):
        state = (pairs[..., 0] - pairs[..., 1]) / (2 * AMP)
        field = state[..., :28]
        port = state[..., 28]
        q = read(field)
        errors = {
            "z": abs(field - z).max(),
            "p": abs(port - p).max(),
            "idle": abs(state[..., B:REF]).max(),
            "q": abs(q - read(z)).max(),
            "balance": abs(q - expected).max(),
            "stock": abs((field * field).sum() + (port * port).sum() - stock),
            "net": abs(q.sum()),
        }
        rec = {
            "t": 5 * t,
            "z": field.tolist(),
            "p": port.tolist(),
            "q": q.tolist(),
            "errors": errors,
        }
        records.append(rec)
        if t == STEPS:
            break
        w = exterior(z)
        j = active * (p[..., None] - w @ EDGES.T)
        z = w + j @ EDGES
        p = j.sum(-1) - p
        for phase in range(5):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            pairs = raw[..., :CTRL].reshape((*SH, REF + 3, 2))
            require(pairs.min() > 0, "rails")
            env = max(
                env,
                abs(pairs.mean(-1) - U).max(),
                abs((pairs[..., REF:, 0] - pairs[..., REF:, 1]) / 2 - R).max(),
                abs(raw[..., CTRL:] - flags).max(),
            )
            if phase == 2:
                actual = (
                    pairs[..., G + 29 : G + 35, 0] - pairs[..., G + 29 : G + 35, 1]
                ) / (2 * AMP)
                rec["j"] = actual.tolist()
                errors["j"] = abs(actual - j).max()
                for d in range(6):
                    x = actual[..., d]
                    expected += (np.roll(x, V[d], (0, 1, 2)) - x) / 2
    maxima = {
        k: max(a["errors"].get(k, 0.0) for a in records) for k in records[0]["errors"]
    }
    require(env < 1e-12 and max(maxima.values()) < 1e-10, "native section")
    return {
        "mask": mask.tolist(),
        "kind": kind,
        "env": env,
        "maxima": maxima,
        "records": records,
    }


def main():
    step, data = build()
    off = np.full(SH, -1)
    layouts = {"off": off}
    for i in range(6):
        mask = off.copy()
        mask[O] = i
        layouts[f"axis{i}"] = mask
    rng = np.random.default_rng(41729)
    layouts["random"] = rng.choice([-1] * 6 + list(range(6)), size=SH)
    for name, dirs in (("square", [0, 2, 1, 3]), ("reverse", [2, 0, 3, 1])):
        mask = off.copy()
        site = np.zeros(3, dtype=int)
        for d in dirs:
            mask[tuple(site)] = d
            site += V[d]
        layouts[name] = mask
    runs = {}
    for name, mask in layouts.items():
        for kind in (
            ["port", "field"]
            if name in ("square", "reverse", "random", "off")
            else ["port"]
        ):
            runs[name + "_" + kind] = trial(step, mask, kind)
    runs["square_blank"] = trial(step, layouts["square"], "blank")
    print(
        N,
        data["sha"],
        len(runs),
        {
            k: max(x["maxima"][k] for x in runs.values())
            for k in runs["off_port"]["maxima"]
        },
    )
    write(
        "flag_selector",
        dict(
            **data,
            H=H,
            U=U,
            R=R,
            species=N,
            amp=AMP,
            shape=SH,
            runs=runs,
            scope="5 cubed periodic, supplied masks -1 off, 0..5 +x,-x,+y,-y,+z,-z. Normalized contrasts divided by .001. Field start ell_+x origin. Port start p origin. j at t+3 in record for t. One random mask seed 41729 with equal active and inactive probabilities. No bulk inference.",
        ),
    )


if __name__ == "__main__":
    main()
