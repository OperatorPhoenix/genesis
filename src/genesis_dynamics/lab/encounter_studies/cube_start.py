"""Compensated idle duplicate edit, with all launches supplied before tick one."""

from itertools import product
from unittest.mock import patch

import numpy as np

from . import triad_chain
from .triggerport import TAU, P, contrast, require, write

BOX = (5, 5, 5)


def run(g, initial, step, f, change, w):
    a = initial.copy()
    if w is not None:
        a[..., g.aux : g.aux + 6] = w + (w + TAU) / 3 * np.array([1, -1] * 3)
    a[..., g.x] = 0.12
    a[..., g.x[6]] = 0.96
    cube = np.s_[:2, :2, :2]
    a[cube][..., g.x[6, 0]] += change
    a[cube][..., g.x[6, 1]] = np.sqrt(2 * 0.96**2 - (0.96 + change) ** 2)
    b = g.banks[2]
    a[..., b : b + 56 : 2] += 0.001 * f
    a[..., b + 1 : b + 56 : 2] -= 0.001 * f
    history = []
    scores = []
    for t in range(19):
        if t:
            a = step.step(a.ravel()).reshape(a.shape)
        if t in (0, 1, 8, 10, 18):
            scores.append(a[..., g.x].copy())
        z = contrast(a, g.banks[0], 29)
        amp = (z[..., :28] * f).sum() / 24
        history.append(
            {
                "t": t,
                "amplitude": amp,
                "off": abs(z[..., :28] - f * amp).max(),
                "port": abs(z[..., 28]).max(),
                "trigger": abs(a[..., g.h : g.h + 6]).max(),
                "selected": abs(a[..., g.x[:6]]).max(),
                "idle": a[0, 0, 0, g.x[6, 0]],
            }
        )
    return {"change": change, "aux": w, "history": history}, np.stack(scores)


def main():
    with patch.object(triad_chain, "BOX", BOX):
        g, initial, step, info = triad_chain.build()
    f = np.zeros((*BOX, 28))
    for site in product(range(2), repeat=3):
        x, y, z = [2 * i + d for i, d in enumerate(site)]
        for i, j in ((x, y), (y, z), (z, x)):
            f[site][P.index((min(i, j), max(i, j)))] = 1 if i < j else -1
    require(np.sum(f * f) == 24, "cube")
    runs = []
    for w in (None, 0.11):
        base, ref = run(g, initial, step, f, 0, w)
        runs.append(base)
        for delta in (0.01, -0.01):
            row, scores = run(g, initial, step, f, delta, w)
            row["max_control_gap"] = (
                abs(scores - ref).max(axis=(1, 2, 3, 4, 5)).tolist()
            )
            row["amplitude_change"] = [
                row["history"][t]["amplitude"] - base["history"][t]["amplitude"]
                for t in (8, 18)
            ]
            print(w, delta, row["max_control_gap"], row["amplitude_change"], flush=True)
            runs.append(row)
    write(
        "cube_start",
        dict(
            **info,
            runs=runs,
            scope="Periodic binary64 controls through t18. Null aux means ideal. Contender gaps measured at 0,1,8,10,18. No distant shell or large-volume extrapolation.",
        ),
    )


if __name__ == "__main__":
    main()
