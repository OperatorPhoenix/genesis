"""Theory's prepared reciprocal exchange. Separate parent law and separate intervention arm."""

from itertools import product

import numpy as np

from .. import momentum as m
from ..runtime import digest, require
from .audit import advance, write
from .screen import OUT, glyphs, v

HOME = 200
N = 409
EXPECTED = {7: (185, 141), 153: (86, 160), 112: (56, 56)}


def prepare(s, patch=True, flanks=True, core=True):
    z = m.seed(s, N, HOME)
    if not core:
        z *= 0
    for x, k in ([(-1, 6), (2, 15)] if flanks else []) + (
        [(4, 14), (5, 14), (6, 0)] if patch else []
    ):
        z[HOME + x] = m.AMP * (1 - 2 * ((k >> np.arange(4)) & 1))
    return z


def trial(s, donor=None, mirror=False, keep=None, **kwargs):
    _, st = m.build(N)

    def step(z):
        return st.step(z.ravel()).reshape(z.shape)

    def orient(z):
        if mirror:
            return np.roll(z[::-1], 2 * HOME + 2 - N, axis=0)
        return z

    z = orient(prepare(s, **kwargs))
    history = [z]
    for i in range(6):
        z = step(z)
        if i == 0:
            z = orient(z).copy()
            if donor is not None:
                z[HOME + 3] = step(prepare(donor))[HOME + 3]
            if keep is not None:
                q = np.zeros_like(z)
                q[HOME + keep : HOME + keep + 2] = z[HOME + keep : HOME + keep + 2]
                z = q
            z = orient(z)
        history.append(z)
    a, b = EXPECTED[s][0], EXPECTED[donor if donor is not None else s][1]
    expected = [(HOME - 1, a), (HOME + 4, b)]
    if keep is not None:
        expected = [expected[int(keep == 3)]]
    out = list(glyphs(orient(z)))
    if not kwargs:
        for i in range(343):
            q = orient(z)
            require(q.any(1).sum() == 2 * len(expected), "extra matter")
            for x, k in expected:
                pair = q[x : x + 2]
                require(
                    abs(pair).min() > 0.49
                    and int((pair.ravel() < 0) @ (1 << np.arange(8))) == k,
                    "exchange",
                )
            if i < 342:
                z = step(z)
                expected = [advance(*p) for p in expected]
    return {
        "s": s,
        "donor": donor,
        "mirror": mirror,
        "keep": keep,
        "options": kwargs,
        "trace6": digest(np.array(history)),
        "at6": out,
        "drifts": [v(k) for x, k in out],
        "sites6": int(history[-1].any(1).sum()),
        "last": digest(z),
    }


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = [
        trial(s, mirror=b, keep=k)
        for s, b, k in product(EXPECTED, (False, True), (None, 0, 3))
    ]
    rows.extend(trial(s, 160 - s, b) for s, b in product((7, 153), (False, True)))
    for s in EXPECTED:
        for k in ("core", "patch", "flanks"):
            rows.append(trial(s, **{k: False}))
    for row in rows[-9:]:
        s = row["s"]
        target = {
            "core": [],
            "patch": [(HOME - 1, EXPECTED[s][0])],
            "flanks": [(HOME, s)],
        }
        expected = target[next(iter(row["options"]))]
        require(
            row["at6"] == expected and row["sites6"] == 2 * len(expected), "control"
        )
    write("exchange", rows)
    print(len(rows))


if __name__ == "__main__":
    main()
