"""Single selected site, no other active flags. Same native graph as coldtriad."""

from itertools import product

import numpy as np

from .contender import H
from .detector_arms import add, norm2, walk
from .triad_chain import O, build
from .triggerport import EDGES, P, contrast, require, write


def arm(i, j):
    v = np.zeros(28)
    for b, sign in ((i, 1), (j, -1)):
        v[P.index((b, 6))] = sign
        v[P.index((b, 7))] = -sign
    return v


def trial(g, initial, step, s, t, eps):
    z = {(1, 0, 0): s * arm(1, 2), (0, 1, 0): t * arm(3, 0)}
    raw = initial.copy()
    b = g.banks[0]
    for x, a in z.items():
        raw[x][b : b + 56 : 2] += a * eps / np.sqrt(8)
        raw[x][b + 1 : b + 56 : 2] -= a * eps / np.sqrt(8)
    w = walk(z)
    double = walk(w) if w else {}
    open_error = norm2(add(double, z, -1))
    proj = [(x, (a @ EDGES.T).tolist()) for x, a in w.items()]
    if s == -t:
        require(
            open_error == 0
            and all(np.all(a @ EDGES.T == 0) for a in [*z.values(), *w.values()]),
            "all-layout hidden",
        )
    hits = []
    hist = []
    rows = []
    for n in range(47):
        if n:
            raw = step.step(raw.ravel()).reshape(raw.shape)
        hs = raw[..., g.h : g.h + 6]
        hits.extend([[n, *idx, hs[tuple(idx)]] for idx in np.argwhere(hs > 0)])
        if n % 10 == 2:
            a = contrast(raw, g.gated[3] - 12, 6)
            rows.append(
                {
                    "n": n,
                    "origin": a[O].tolist(),
                    "other": a[1, 1, 0].tolist(),
                    "peak": abs(a).max(),
                }
            )
        hist.append(
            {
                "n": n,
                "xyz": raw[O][-3:].tolist(),
                "r": raw[O][-3] - raw[O][-2],
                "h": raw[O][g.h],
            }
        )
    print(s, t, eps, hits, hist[-1], flush=True)
    return {
        "signs": [s, t],
        "eps": eps,
        "open": proj,
        "double_error": open_error,
        "history": hist,
        "hits": hits,
        "projections": rows,
    }


def main():
    g, initial, step, info = build()
    initial[..., g.x] = 0
    initial[..., g.x[6]] = H
    initial[O][g.x[6]] = 0
    initial[O][g.x[0]] = H
    runs = [
        trial(g, initial, step, s, t, eps)
        for eps, s, t in product((0.008, 0.009), (1, -1), (1, -1))
    ]
    runs.append(trial(g, initial, step, 0, 0, 0))
    write(
        "cold_layout",
        dict(
            **info,
            runs=runs,
            scope="Only origin +x, elsewhere idle. Raw t0 through t46. Open arrays and squared double error use unscaled coefficients. Exact hidden identity separate from finite precision check.",
        ),
    )


if __name__ == "__main__":
    main()
