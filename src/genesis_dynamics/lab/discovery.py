"""Bounded experiments. Classifications apply only to the recorded window."""

from itertools import product

import numpy as np

from .kernel import PIN
from .runtime import Universe, digest, measure


def inspect_window(u, horizon=96):
    """Look for a compact relative orbit on a 1D ring. Keep failures and scope."""
    prefix = horizon - 16
    u.advance(horizon, reduce=False)
    f = np.array(u.frames(prefix, horizon))
    support = np.count_nonzero(np.linalg.norm(f, axis=-1) > 1e-8, axis=1)
    verdict = "unclassified"
    residual = None
    shift = None
    if not np.any(f[-1]):
        verdict = "extinct"
    elif np.all(support == 2):
        errors = {
            d: float(abs(f[4:] - np.roll(f[:-4], d, axis=1)).max())
            for d in range(-4, 5)
        }
        winner = min(errors, key=errors.get)
        residual = errors[winner]
        if residual < 1e-8:
            shift = winner
            verdict = "rest" if shift == 0 else "left" if shift < 0 else "right"
    return {
        "config": u.config,
        "csr": u.csr.csr_sha256,
        "start": digest(u.start),
        "state": digest(u.z),
        "verdict": verdict,
        "sites": int(support[-1]),
        "shift4": shift,
        "residual": residual,
    }


def sweep():
    rows = []
    for m in range(1, 9):
        for d in (-1, 1):
            rows.append(inspect_window(Universe(mult=m, direction=d)))
        for seed in range(4):
            rows.append(inspect_window(Universe(world="spark", seed=seed, mult=m)))
    return {
        "kernel": PIN,
        "world": "interference",
        "ticks": 96,
        "protocol": "16 final transitions. Two sites above 1e-8 and a four-tick shift residual under 1e-8. Exact zero counts as extinction. A window is not a proof.",
        "results": rows,
    }


def controls():
    """Run the square, break its balance, then compare two cores to isolated controls."""
    trials = []
    for direction, knockout in product((1, -1), (False, True)):
        u = Universe(world="square", direction=direction)
        initial = measure("square", u.z)["q"]
        u.advance(2)
        q = measure("square", u.z)["q"]
        if knockout:
            # At t=2 both diagonal sites have opposite primary signs.
            u.edit(6 * 12 + 6, u.z[5, 5].tolist())
        u.advance(126)
        trials.append(
            {
                "direction": direction,
                "knockout": knockout,
                "q0": initial,
                "q2": q,
                "q128": measure("square", u.z)["q"],
                "peak": float(abs(u.z).max()),
                "record": u.export(),
            }
        )
    pair = Universe(world="well")
    isolated = [pair.fork(), pair.fork()]
    for branch, start in zip(isolated, (35, 28)):
        for i in (start, start + 1):
            branch.edit(i, [0, *branch.z[i, 1:]])
    sample = []
    for t in (0, 12, 32, 64, 128, 256, 512, 1024, 2048, 5000):
        for u in [pair, *isolated]:
            u.advance(t - u.tick)
        pos = [measure("well", u.z)["centers"] for u in isolated]
        sample.append(
            {
                "t": t,
                "pair_gap": measure("well", pair.z)["gap"],
                "isolated_gap": float(abs(pos[0][0][0] - pos[1][0][0]))
                if all(len(x) == 1 for x in pos)
                else None,
            }
        )
    return {
        "square": trials,
        "attraction": sample,
        "control_records": [u.export() for u in [pair, *isolated]],
        "protocol": "Same wiring. Compare A-channel component centroids above 0.05 with isolated seeds. No inertial or charge inference.",
    }
