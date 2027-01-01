"""Unforced pairs. Short periodic screen only. Recheck candidates on a larger domain."""

import json
from itertools import product

import numpy as np

from ..challenge import CHOSEN
from ..kernel import ROOT
from ..search import m, run, start

OUT = ROOT / "work/geodesic_lab/natural"


def glyphs(z, floor=0.5):
    a = np.abs(z[:, :4]).min(1) > floor
    for x in np.flatnonzero(a & np.roll(a, -1)):
        s = int((z[[x, (x + 1) % len(z)], :4].ravel() < 0) @ (1 << np.arange(8)))
        if s in m.META:
            yield int(x), s


def v(s):
    return str(m.META[s][2])


def case(l, r, d, n=81, x=30, t=48, p=CHOSEN):
    return run(p, start("none", n, x, l) + start("none", n, x + d, r), t)


def grid():
    # Departure, incoming projectile, and slower approaches
    yield from product(sorted(m.META), [78, 27, 7, 20, 4], range(5, 14))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "pairs.jsonl").open("w") as f:
        for l, r, d in grid():
            h = case(l, r, d)
            out = list(glyphs(h[-1]))
            change = any(v(s) not in (v(l), v(r)) for x, s in out)
            print(
                json.dumps(
                    [
                        l,
                        r,
                        d,
                        v(l),
                        v(r),
                        [(x, s, v(s)) for x, s in out],
                        int(h[-1, :, :4].any(1).sum()),
                        change,
                    ]
                ),
                file=f,
                flush=True,
            )
            if change:
                print(l, r, d, out, flush=True)


if __name__ == "__main__":
    main()
