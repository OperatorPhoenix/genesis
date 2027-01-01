"""One timing phase changes while keeping the other signal and all scalars bit identical."""

import json

import numpy as np

from .unlike_pair import OUT, evolve, main, prepare, require, rule
from .unlike_read import lineage, read


def overlap(a):
    return np.minimum((a[:, 3:5] ** 2).sum(1), (a[:, 5:] ** 2).sum(1)).sum(1)


def run(_, fn):
    _, csr = rule(128, "base")
    baseline = np.load(OUT / "unlike_metrics.npz")
    logs = {}
    traces = {}
    for d in (16, 18, 20):
        name = f"{d}_0_1_both"
        a = read(name)
        for i in range(2):
            key = f"{d}_{'AB'[i]}"
            x = prepare(d, 0, 1)
            y = prepare(d, 4, 1) if i == 0 else prepare(d, 0, 5)
            z = x.copy()
            sl = slice(3 + 2 * i, 5 + 2 * i)
            z[sl] = y[sl]
            fixed = np.r_[0:3, 5 - 2 * i : 7 - 2 * i]
            require(x[fixed].tobytes() == z[fixed].tobytes(), "fixed launch")
            require(
                abs((x[sl] ** 2 - z[sl] ** 2).reshape(2, -1, 2).sum((0, 1))).max()
                < 1e-13,
                "matching stock",
            )
            b, m, _, log = evolve(fn, csr, z, 0)
            np.save(OUT / f"unlike_cross_{key}.npy", b)
            other = 1 - i
            u, v = lineage(a, other), lineage(b, other)
            delta = abs((u**2 - v**2).sum(1)).sum(1)
            signed = np.sqrt(((u - v) ** 2).sum((1, 2)))
            shift = (m[:, other, 0] - baseline[name][:, other, 0]) / sum(
                log["stock"][other]
            )
            ov = np.maximum(overlap(a), overlap(b))
            t = int(np.flatnonzero(ov > 0.01)[0]) if ov.max() > 0.01 else len(ov)
            log.update(
                original_scalar_gap=abs(x[:3] - y[:3]).max(1).tolist(),
                initial_overlap=ov[0],
                first_over_01=t if t < len(ov) else None,
                peak_overlap=ov.max(),
            )
            for label, w in [("wave", signed), ("power", delta), ("centroid", shift)]:
                active = np.flatnonzero(abs(w) > 1e-10)
                log[label] = {
                    "first_above_1e_minus10": int(active[0]) if active.size else None,
                    "early_peak": abs(w[:t]).max(),
                    "late_peak": abs(w[t:]).max() if t < len(w) else None,
                    "peak": abs(w).max(),
                    "end": w[-1],
                }
            logs[key] = log
            traces[key] = np.column_stack(
                (overlap(a), overlap(b), signed, delta, shift, m.reshape(len(m), -1))
            )
    np.savez(OUT / "unlike_cross_traces.npz", **traces)
    (OUT / "unlike_cross.json").write_text(json.dumps(logs, indent=2))


if __name__ == "__main__":
    main(run)
