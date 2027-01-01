"""Continuous raw passage through the paired scalar rail on uniform 5-cubes."""

from hashlib import sha256

import numpy as np

from .audit import OUT
from .wavework import SH, Reciprocal, U, contrast, energy, put, require, write


def launch(g, step, v, phase, carrier):
    x = np.zeros((*SH, 6))
    f = np.sign(v) * U / 2 + phase * v
    x[..., 2] = f
    x[..., 5] = f - v
    if carrier:
        x[..., 0] = abs(v)
        x[..., 4] = abs(v)
    raw = g.blank()
    put(raw, g.banks[0], x)
    saved = []
    first = None
    trace = []
    for tick in range(101):
        one = raw[0, 0, 0]
        require(
            np.array_equal(raw, np.broadcast_to(one, raw.shape)), "uniform exact copy"
        )
        saved.append(one.copy())
        if first is None and np.min(one) <= 0:
            first = {"tick": tick, "rail": int(np.argmin(one)), "value": one.min()}
        if tick % 5 == 0:
            state = contrast(raw, g.banks[0], 6)
            current = state[0, 0, 0]
            a, b, F, c, d, G = current
            # Avoid cancellation in the scalar energy when the increment is tiny.
            speed = F - G
            total = (
                speed**2
                + a * a
                + b * b
                + c * c
                + d * d
                - (1 + 2 * (F + G)) * (a * c + b * d)
            )
            orig = energy(state)
            pairs = one[g.banks[0] : g.banks[0] + 12].reshape(6, 2)
            trace.append(
                {
                    "n": tick // 5,
                    "contrast": current.tolist(),
                    "mean": pairs.mean(1).tolist(),
                    "velocity": speed,
                    "ratio": speed / v,
                    "raw_increment_ratio": (F - trace[-1]["contrast"][2]) / v
                    if trace
                    else None,
                    "H": total,
                    "Q": c * b - d * a,
                    "H_scaled": total / v**2,
                    "Q_scaled": (c * b - d * a) / v**2,
                    "direct_H": orig["total"] / np.prod(SH),
                    "direct_Q": orig["charge"] / np.prod(SH),
                }
            )
        if tick < 100:
            raw = step.step(raw.ravel()).reshape(raw.shape)
    return {
        "v": v,
        "phase": phase,
        "carrier": carrier,
        "first_nonpositive": first,
        "minimum": np.min(saved),
        "H_drift": max(abs(t["H"] - trace[0]["H"]) for t in trace),
        "Q_drift": max(abs(t["Q"] - trace[0]["Q"]) for t in trace),
        "trace": trace,
    }, np.stack(saved)


def main():
    g = Reciprocal()
    step, graph = g.compile()
    rows = []
    saved = []
    for scale in (1e-7, 4 * 2**-20):
        for carrier in (False, True):
            for phase in (0.0, 0.125, 0.25, 0.30, 0.40, 0.5, 0.75, 1.0):
                for sign in (1, -1):
                    row, snap = launch(g, step, sign * scale, phase, carrier)
                    rows.append(row)
                    saved.append(snap)
                    if sign == 1:
                        print(
                            scale,
                            carrier,
                            phase,
                            row["first_nonpositive"],
                            [
                                round(float(row["trace"][n]["ratio"]), 7)
                                for n in (1, 2, 3, 4, 10, 20)
                            ],
                            flush=True,
                        )
    path = OUT / "rail_crossing.npz"
    np.savez_compressed(path, raw=np.stack(saved))
    write(
        "rail_crossing",
        {
            "graph": graph,
            "shape": SH,
            "banks": g.banks,
            "U": U,
            "tau": 2**-20,
            "scope": "Native uniform launches, no edits after tick zero. Snapshot axes trial, tick 0..100, species. Every site verified identical. H and Q per site evaluated on contrasts only, after clipping no conservation assumed. Ratio uses paired current minus stored lag, raw_increment_ratio uses successive observed currents.",
            "raw_sha256": sha256(path.read_bytes()).hexdigest(),
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
