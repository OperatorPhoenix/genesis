"""Factorial grafts on parity-reset cut10. No claim these states form autonomously."""

import numpy as np

from .clock_archive import ARCH, TIMES
from .late_export import (
    N,
    flat,
    isolate,
    kick,
    main,
    mix,
    powers,
    require,
    template,
    views,
    write,
)
from .plane import OUT


def parents(march, t, side):
    if t == 1792:
        result = []
        for name in ("solo", "pair"):
            with np.load(
                ARCH / f"{name}_1792_{side}_10_1.npz", allow_pickle=False
            ) as a:
                result.append(np.pad(a["initial"], ((0, 0), (1024, 1024)), mode="edge"))
        return result
    result = []
    for src in (template(N, 2 if side else 0, side), mix(N, 24, 2)):
        q = flat(src)
        march(q, t)
        result.append(isolate(q, side, 10, "reset"))
    return result


def trial(march, fn, q, side, tag):
    n = q.shape[1]
    center = n // 2 + side
    w = slice(center - 8, center + 9)
    initial = powers(q)
    y = flat(kick(views(q), center, 1e-6))
    delta = np.linalg.norm(y - q)
    buf = np.empty_like(q)
    cuts = np.array([16, 48, 128])
    l, r = center - cuts, center + cuts
    out = np.zeros((2, 3))
    frames = []
    logs = []
    guard = 1.0
    take = set(TIMES)
    for t in range(0, 8193, 2):
        if t in take:
            frames.append(q[:, w].copy())
        if t % 128 == 0:
            p = (q[3:5] ** 2).sum(0)
            exp = np.array([[p[:i].sum() for i in l], [p[i + 1 :].sum() for i in r]])
            if t == 0:
                base = exp
            require(
                abs(exp - base - out).max() < 1e-10
                and abs(initial - powers(q)).max() < 1e-10,
                "continuity",
            )
            logs.append(
                {
                    "t": t,
                    "gain": float(np.linalg.norm(y - q) / delta),
                    "local": float(p[w].sum()),
                    "center": float(np.arange(-8, 9) @ p[w] / p[w].sum()),
                    "angle": float(np.arctan2(q[4, center], q[3, center])),
                    "outside": exp.tolist(),
                    "net": out.tolist(),
                }
            )
        if t == 8192:
            break
        out[0] += q[4, l] ** 2 - q[3, l - 1] ** 2
        out[1] += q[3, r] ** 2 - q[4, r + 1] ** 2
        require(fn(n, 2, q, buf) == 1, "active")
        if t + 1 in take:
            frames.append(buf[:, w].copy())
        require(not (q[:, [0, -1]][2:].any() or buf[:, [0, -1]][2:].any()), "halo")
        if t % 128 == 0:
            guard = min(guard, float(q[:2].min()), float(buf[:2].min()))
            march(y, 128)
    require(len(frames) == len(TIMES), "samples")
    np.savez_compressed(
        OUT / ("graft_" + tag + ".npz"), local=np.array(frames), t=TIMES
    )
    return {
        "trace": logs,
        "peak": max(z["gain"] for z in logs),
        "end": logs[-1]["gain"],
        "slip": float(np.diff(np.unwrap([z["angle"] for z in logs])).sum()),
        "min_sample_r": guard,
    }


def run(march, fn):
    rows = []
    for t in (6144, 1792):
        for side in (0, 24):
            z = parents(march, t, side)
            require(abs(powers(z[0]) - powers(z[1])).max() < 1e-12, "matched power")
            for sig, h, r in (
                (0, 0, 0),
                (1, 1, 1),
                (1, 0, 0),
                (0, 1, 1),
                (1, 0, 1),
                (1, 1, 0),
                (0, 1, 0),
                (0, 0, 1),
            ):
                x = z[sig].copy()
                x[:2] = z[r][:2]
                x[2] = z[h][2]
                key = f"{sig}{h}{r}"
                tag = f"{t}_{side}_{key}"
                result = trial(march, fn, x, side, tag)
                print(
                    tag,
                    result["peak"],
                    result["end"],
                    result["slip"],
                    np.array(result["trace"][-1]["net"]).sum(0)[-1],
                    flush=True,
                )
                rows.append(dict(t=t, side=side, key=key, **result))
                write("survivor_graft", {"rows": rows})


if __name__ == "__main__":
    main(run)
