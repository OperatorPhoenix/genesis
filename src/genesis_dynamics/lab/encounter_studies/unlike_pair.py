"""Unlike timing controls. Even tick state and previous odd tick from native-row equivalent march."""

import json

import numpy as np

from .fabric_freeze import ROOT
from .pair_clocks import materialize, require, rule, template
from .pair_removal import flat, main, views

OUT = ROOT / "work/geodesic_lab/natural"
END = 2048
N = 2 * END + 256
C = N // 2
J = np.arange(N) - C
WIN = slice(C - 12, C + 33)
CUT = 1024


def prepare(d, l, r):
    a = template(N, l, 0)
    b = template(N, r, d)
    w = 0.5 + 0.5 * np.sign(a[2] - b[2])
    return flat(
        tuple(w * x + (1 - w) * y for x, y in zip(a[:3], b[:3], strict=True))
        + (a[3], b[4])
    )


def evolve(fn, csr, z, start):
    data = np.empty((END - start + 1, 7, 45))
    tmp = np.empty_like(z)
    stats = []

    def record(state, t):
        arr = []
        for i in range(2):
            bank = 3 + 2 * ((i + t) % 2)
            x, y = state[bank : bank + 2]
            p = x * x + y * y
            arr.append(
                [
                    p @ J,
                    p[J > 9].sum(),
                    p[: C - 12].sum(),
                    p[C + 33 :].sum(),
                    x[9 + C] ** 2 - y[10 + C] ** 2 if bank == 3 else 0,
                ]
            )
        stats.append(arr)

    peak = 0.0
    budget = np.array([(a.reshape(2, -1, 2) ** 2).sum((0, 1)) for a in (z[3:5], z[5:])])
    require(budget.max() < 1.1, "power cap")
    worst = 0.0
    record(z, start)
    for t in range(start, END + 1, 2):
        if t == CUT:
            saved = z.copy()
        if t in (start, END - 8):

            def rails(state):
                return materialize(views(state[:, C - 64 : C + 64]))

            check = rails(z)
            base = t
        data[t - start] = z[:, WIN]
        if t == END:
            break
        require(fn(N, 2, z, tmp) == 1, "guard")
        data[t - start + 1] = tmp[:, WIN]
        record(tmp, t + 1)
        record(z, t + 2)
        if t - base < 8:
            for state in (tmp, z):
                check = csr.step(check.ravel()).reshape(128, 23)
                worst = max(worst, float(abs(rails(state) - check)[8:-8].max()))
        if t % 64 == 0 or t + 2 == END:
            stock = np.array(
                [(a.reshape(2, -1, 2) ** 2).sum((0, 1)) for a in (z[3:5], z[5:])]
            )
            peak = max(
                peak,
                float(
                    abs(
                        stock - budget[:, ::-1]
                        if (t + 2 - start) % 4
                        else stock - budget
                    ).max()
                ),
            )
    require(peak < 1e-9 and worst < 1e-11, "transport")
    stats = np.array(stats)
    require(
        abs(np.diff(stats[:, :, 1], axis=0) - stats[:-1, :, 4]).max() < 1e-12,
        "cut flux",
    )
    return data, stats, saved, {"stock": budget.tolist(), "drift": peak, "csr": worst}


def remove(z, i):
    x = z.copy()
    if i == 0:
        x[5:] = 0
    if i == 1:
        x[3:5] = 0
    return x


def run(_, fn):
    _, csr = rule(128, "base")
    rows = {}
    metrics = {}
    for d, l, r, scramble in [
        (16, 0, 1, 0),
        (18, 0, 1, 0),
        (20, 0, 1, 0),
        (18, 4, 1, 0),
        (18, 0, 5, 0),
        (18, 0, 1, 1),
        (18, 4, 1, 1),
        (18, 0, 5, 1),
    ]:
        z = prepare(d, l, r)
        if scramble:
            for k in [3, 5]:
                for j in range(6, 13):
                    ix = C + j
                    x, y = z[k : k + 2, ix]
                    z[k : k + 2, ix] = (-y, x) if (j + k // 2) % 2 else (y, -x)
        for key, x, start in [
            ("both", z.copy(), 0),
            ("left", remove(z, 0), 0),
            ("right", remove(z, 1), 0),
        ]:
            data, stat, mid, info = evolve(fn, csr, x, start)
            tag = f"{d}_{l}_{r}_{key}" + ("_rot" if scramble else "")
            metrics[tag] = stat
            np.save(OUT / f"unlike_{tag}.npy", data)
            rows[tag] = info
            if not scramble and key == "both" and (d, l, r) == (18, 0, 1):
                for i in range(2):
                    v, stat, _, c = evolve(fn, csr, remove(mid, i), CUT)
                    metrics[f"cut{i}"] = stat
                    np.save(OUT / f"unlike_cut{i}.npy", v)
                    rows[f"cut{i}"] = c
    np.savez(OUT / "unlike_metrics.npz", **metrics)
    (OUT / "unlike_checks.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    main(run)
