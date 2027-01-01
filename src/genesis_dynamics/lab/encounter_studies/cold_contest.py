"""Cold directional packet, iid competition panel and distinct conditioned control."""

from hashlib import sha256

import numpy as np

from .cold_layout import arm
from .triad_chain import BOX, O, build
from .triggerport import contrast, write


def trial(g, initial, step, kind, bank=0):
    raw = initial.copy()
    b = g.banks[bank]
    shift = (-bank) % 10
    if kind != "blank":
        for pos, v in [
            ((1, 0, 0), arm(1, 2)),
            ((0, 1, 0), arm(3, 0) * (1 if kind == "bright" else -1)),
        ]:
            raw[pos][b : b + 56 : 2] += 0.009 * v / np.sqrt(8)
            raw[pos][b + 1 : b + 56 : 2] -= 0.009 * v / np.sqrt(8)
    hits = []
    history = []
    stages = []
    for t in range(61):
        if t:
            raw = step.step(raw.ravel()).reshape(raw.shape)
        hs = raw[..., g.h : g.h + 6]
        hits.extend([[t, *i, hs[tuple(i)]] for i in np.argwhere(hs > 0)])
        cell = raw[O]
        history.append(
            {
                "t": t,
                "xyz": cell[-3:].tolist(),
                "h": cell[g.h],
                "x0": cell[g.x[0, 0]],
                "min_h": hs.min(),
                "triangle_peak": abs(raw[..., -3:]).max(),
            }
        )
        if t >= shift and (t - shift) % 10 in (0, 2, 4):
            offset, count = {
                0: (g.banks[0], 29),
                2: (g.gated[3] - 12, 6),
                4: (g.gated[4], 12),
            }[(t - shift) % 10]
            v = contrast(raw, offset, count)
            stages.append(
                {
                    "t": t,
                    "origin": v[O].tolist(),
                    "peak": abs(v).max(),
                    "sq": (v * v).sum(),
                    "origin_plus": cell[offset],
                    "origin_minus": cell[offset + 1],
                }
            )
    print(
        kind,
        history[shift + 2]["x0"],
        history[shift + 5]["h"],
        history[shift + 6]["xyz"][0],
        history[-1]["xyz"][0],
        len(hits),
        flush=True,
    )
    return {"kind": kind, "hits": hits, "history": history, "stages": stages}


def main():
    g, initial, step, info = build()
    cases = []
    for seed in range(99810, 99819):
        rng = np.random.default_rng(seed)
        X = rng.uniform(0.1, 1, (*BOX, 7, 8))
        conditional = seed == 99818
        if conditional:
            # A separate box-conditioned sample, no rejection search.
            X[O][0] = rng.uniform(0.96, 1, 8)
            X[O][1:] = rng.uniform(0.1, 0.14, (6, 8))
        initial[..., g.x] = X
        scores = (X * X).mean(-1)
        print(seed, conditional, flush=True)
        runs = [trial(g, initial, step, k) for k in ("bright", "opposite", "blank")]
        cases.append(
            {
                "seed": seed,
                "conditional": conditional,
                "sha256": sha256(X.tobytes()).hexdigest(),
                "origin": X[O].tolist(),
                "winner": scores.argmax(-1).tolist(),
                "runs": runs,
            }
        )
    write(
        "cold_contest",
        dict(
            **info,
            cases=cases,
            scope="Uninterrupted through tick 60, no later edits, bright ++ and opposite +− at .009 versus blank. NumPy default_rng iid uniform [.1,1] in shape (5,5,7,7,8) for 99810..99817, shared across three starts. Separate 99818 redraws origin group 0 in [.96,1], groups 1..6 in [.1,.14] only. Winner from initial mean squares is diagnostic. No whole-signal conservation assumed.",
        ),
    )


if __name__ == "__main__":
    main()
