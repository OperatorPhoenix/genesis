"""All ten phases populated from a single square, one native tick on a 5³ torus."""

from hashlib import sha256

import numpy as np

from .audit import OUT
from .contender import H, circuit, init, loops, peak
from .contender_raw import projected
from .triggerport import EDGES, SH, TAU, U, contrast, exterior, require, write


def main():
    g = circuit()
    step, data = g.compile()
    mask = np.full(SH, 6)
    sites = [(0, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]
    directions = [0, 2, 1, 3]
    for i, d in zip(sites, directions, strict=True):
        mask[i] = d
    selected = mask[..., None] == np.arange(6)
    X = np.repeat((mask[..., None] == np.arange(7))[..., None], 8, axis=-1) * H
    blank = init(g, X, np.zeros((*SH, 29)))
    base = [blank]

    def tick(raw):
        return step.step(raw.ravel()).reshape(raw.shape)

    for _ in range(10):
        base.append(tick(base[-1]))
    unit = projected(mask, loops(mask))[0]
    state = unit["vector"] * np.sqrt(unit["unit_cost"])
    saved = {"blank": blank, "mask": mask, "unit": state}
    reports = []
    for label, j in (("positive", 0.001), ("negative", -0.001), ("quiet", 0.0005)):
        h = max(0, 16 * (j / 2) ** 2 / (16 / 11 + 32 * U**2) - TAU)
        y = 4 * h / (8 + 16 * h)
        p = j / 2 * (1 + y) / (1 - y)
        zp = state * j
        zp[..., 28] = np.where(mask < 6, p, 0)
        start = init(g, X, zp)
        actual = start
        diffs = []
        for t in range(10):
            diffs.append(actual - base[t])
            actual = tick(actual)
        diffs = np.stack(diffs)
        assembly = blank + diffs.sum(axis=0)
        new = tick(assembly)
        saved[label + "_initial"] = start
        saved[label + "_phase_delta"] = diffs
        saved[label + "_full"] = assembly
        saved[label + "_next"] = new

        def edges(raw):
            return {
                "a": contrast(raw, g.gated[6], 12)[..., ::2],
                "p": contrast(raw, g.gated[6], 12)[..., 1::2],
                "h": raw[..., g.h : g.h + 6],
                "y": raw[..., g.y : g.y + 18 : 3],
                "outgoing": contrast(raw, g.turn, 12)[..., ::2],
                "stored": contrast(raw, g.turn, 12)[..., 1::2],
                "change": contrast(raw, g.gate, 12)[..., ::2],
                "correction": contrast(raw, g.gate, 12)[..., 1::2],
            }

        target = {
            "a": -j / 2,
            "p": p,
            "h": h,
            "y": y,
            "outgoing": j / 2,
            "stored": p,
            "change": j,
            "correction": 2 * p,
        }

        def inspect(raw, target=target):
            v = edges(raw)
            return {
                "fires": int(np.sum(v["h"] > 0)),
                "values": {
                    k: [a[i + (d,)] for i, d in zip(sites, directions, strict=True)]
                    for k, a in v.items()
                },
                "errors": {k: peak(a - target[k] * selected) for k, a in v.items()},
            }

        rec = {
            "label": label,
            "j": j,
            "expected": target,
            "norm": np.linalg.norm(zp),
            "input_error": peak(selected * (exterior(zp[..., :28]) @ EDGES.T + j / 2)),
            "return_error": peak(actual - start),
            "phase_overlap": peak(np.partition(abs(diffs), -2, axis=0)[-2]),
            "before": inspect(assembly),
            "after": inspect(new),
            "max_error": peak(new - assembly),
            "l2_error": np.linalg.norm(new - assembly),
        }
        print(
            label,
            rec["max_error"],
            rec["after"]["fires"],
            rec["after"]["values"]["change"],
            flush=True,
        )
        reports.append(rec)
    path = OUT / "contender_fixed.npz"
    np.savez_compressed(path, **saved)
    write(
        "contender_fixed",
        dict(
            **data,
            shape=SH,
            sites=sites,
            directions=directions,
            unit_cost=unit["unit_cost"],
            raw=path.name,
            sha256=sha256(path.read_bytes()).hexdigest(),
            blank_error=peak(base[1] - blank),
            runs=reports,
            scope="Prepared finite periodic equilibrium only. Phase deltas from single bank launch minus matched blank. No stability inference.",
        ),
    )
    for r in reports:
        require(
            max(
                r["max_error"],
                r["return_error"],
                r["input_error"],
                r["phase_overlap"],
                *r["before"]["errors"].values(),
                *r["after"]["errors"].values(),
            )
            < 1e-13,
            "equilibrium",
        )
        require(
            r["before"]["fires"]
            == r["after"]["fires"]
            == (4 if r["expected"]["h"] else 0),
            "turns",
        )


if __name__ == "__main__":
    main()
