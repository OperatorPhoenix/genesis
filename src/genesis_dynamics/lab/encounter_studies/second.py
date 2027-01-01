"""Second encounters. Initial placements only. Observers do not participate in time evolution."""

import json
from decimal import Decimal as D
from decimal import localcontext

import numpy as np

from ..runtime import digest, require
from .audit import write
from .constraints import select
from .nextscan import CASES, N, X, history, m, seed, step
from .precision import decimal_step
from .screen import OUT

T = 199
P = X + T + 1
H = 80
HELD = [(0.8803, 0.8007), (0.8808, 0.8002)]
# Negative velocity partners in the pilot, fresh stationary partners for validation.
CONTROLS = [(228, 3), (125, 4), (7, 3), (17, 3)]


def launch(k, d):
    c, i, *_ = m.META[k]
    seq, dx, _ = m.DATA["cycles"][c]
    return seed(
        seq[(i - T) % len(seq)],
        P + d - sum(dx[(i - j) % len(dx)] for j in range(1, T + 1)),
    )


def frames(st, z, t):
    yield z
    for _ in range(t):
        z = step(st, z)
        yield z


def signed(z):
    return int((z.ravel() < 0) @ (1 << np.arange(8)))


def outcome(h):
    live = h.any(2)
    sizes = live.sum(1)
    last = h[-1]
    pts = np.flatnonzero(live[-1])
    mask = None
    if len(pts) == 2 and pts[1] == pts[0] + 1 and abs(last[pts]).min() > 0.5:
        k = signed(last[pts])
        if k in m.META:
            mask = [k, str(m.META[k][2])]
    return {
        "dead": int((sizes > 0).sum()) if not sizes[-1] else None,
        "end": len(pts),
        "mask": mask,
        "sites": sizes.tolist(),
        "sign": digest(np.sign(h).astype(np.int8)),
        "thresholds": [
            digest((abs(h) > q).astype(np.uint8)) for q in (1e-6, 0.001, 0.1, 0.5)
        ],
    }


def decimal(st, a, b, k, d):
    def sparse(z):
        return {int(i): D(int(np.sign(z.ravel()[i]))) for i in np.flatnonzero(z)}

    z = {
        i: s * D(str(v))
        for v, j, x in [(a, 38, X), (b, 140, X + 3)]
        for i, s in sparse(seed(j, x)).items()
    }
    z.update({i: s * D(str(m.AMP)) for i, s in sparse(launch(k, d)).items()})
    out = []
    for t in range(T + H + 1):
        if t >= T:
            out.append({i: v for i, v in z.items() if i >= X * 4})
        if t < T + H:
            z = decimal_step(z, st)
    return out


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = m.compile_stencil(N, m.stencil())
    require(csr.n_coords == 4 * N, "layout")
    controls = CASES + HELD + [None]
    first = [
        np.array(list(frames(st, history(*q) if q else seed(177, X + 1), T)))
        for q in controls
    ]
    require(
        all(
            np.array_equal(
                np.flatnonzero(h[-1].any(1)),
                [X + 2 - T, X + 3 - T, P, P + 1] if q else [P, P + 1],
            )
            for h, q in zip(first, controls)
        ),
        "support",
    )
    require(
        all(
            signed(h[T - j, P - j : P - j + 2]) == 177 for h in first for j in range(7)
        ),
        "phase",
    )
    data = []
    pilots = select(json.loads((OUT / "nextscan.json").read_text()))
    for k, d in [(k, d) for d, k in pilots] + CONTROLS:
        fresh = list(frames(st, launch(k, d), T))
        require(
            signed(fresh[-1][P + d : P + d + 2]) == k and fresh[-1].any(1).sum() == 2,
            "partner",
        )
        trials = []
        outputs = []
        for q, base in zip(controls, first):
            z = base[0] + fresh[0]
            for t in range(T + 1):
                require(
                    np.array_equal(z, base[t] + fresh[t])
                    and not (base[t].any(1) & fresh[t].any(1)).any(),
                    "early",
                )
                require(not z[:3].any() and not z[-3:].any(), "seam")
                if t < T:
                    z = step(st, z)
            full = np.array(list(frames(st, z, H)))
            require(not full[:, [0, -1]].any(), "edge")
            local = z.copy()
            local[:X] = 0
            # Independent sufficiency control from the two observed participants.
            h = np.array(list(frames(st, local, H)))
            require(
                np.array_equal(h[:, X:], full[:, X:]) and not h[:, :X].any(), "remnant"
            )
            other = z - local
            require(
                all(
                    np.array_equal(f, g + o)
                    for f, g, o in zip(full, h, frames(st, other, H))
                ),
                "factorization",
            )
            free = local - fresh[-1]
            residual = [
                float(abs(f - g - o).max())
                for f, g, o in zip(h, frames(st, free, H), frames(st, fresh[-1], H))
            ]
            contact = next((i for i, r in enumerate(residual) if r > 1e-12), None)
            w = h[:, P - 90 : P + 91]
            outputs.append(w)
            trials.append(
                {
                    "launch": q,
                    "tip": z[P : P + 2].tolist(),
                    "trace": digest(full),
                    "first": contact,
                    "residual": residual,
                    "outcome": outcome(w),
                }
            )
        y = np.array(outputs)
        rel = np.ptp(y[:4], axis=0)
        t, j, c = map(int, np.unravel_index(rel.argmax(), rel.shape))
        split = {}
        for digits in (5, 6, 7, 8, 9, 10, 12, 14):
            rounded = np.round(y, digits)
            groups = {}
            for i in range(len(y)):
                groups.setdefault(digest(rounded[i, 0]), []).append(i)
            split[digits] = [
                [
                    ids,
                    next(
                        (
                            t
                            for t in range(1, H + 1)
                            if np.ptp(rounded[ids, t], axis=0).max() > 0
                        ),
                        None,
                    ),
                ]
                for ids in groups.values()
                if len(ids) > 1
            ]
        print(
            k,
            d,
            t,
            j - 90,
            c,
            rel.max(),
            split[8],
            [(a["outcome"]["dead"], a["outcome"]["end"]) for a in trials],
            flush=True,
        )
        data.append(
            {
                "k": k,
                "d": d,
                "partner0": np.flatnonzero(fresh[0].any(1)).tolist(),
                "partner": fresh[-1][P + d : P + d + 2].tolist(),
                "trials": trials,
                "split": split,
                "peak": [t, j - 90, c, float(rel.max())],
                "samples": y[:, t, j, c].tolist(),
            }
        )
    write("second", {"csr": csr.csr_sha256, "t": T, "h": H, "tests": data})
    with localcontext() as ctx:
        ctx.prec = 80
        checks = []
        for item in data:
            k, d = item["k"], item["d"]
            t, j, c, _ = item["peak"]
            for q, row in zip(controls[:-1], item["trials"]):
                g = decimal(st, *q, k, d)
                sizes = [len({i // 4 for i in h}) for h in g]
                checks.append(
                    {
                        "k": k,
                        "d": d,
                        "q": q,
                        "sample": str(g[t].get(4 * (P + j) + c, 0)),
                        "sites_match": sizes == row["outcome"]["sites"],
                        "at0": str(g[0][P * 4]),
                    }
                )
        write("second_decimal", checks)
        print(sum(x["sites_match"] for x in checks), len(checks))


if __name__ == "__main__":
    main()
