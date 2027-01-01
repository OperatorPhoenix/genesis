"""Receding source. Vary the preparation only."""

import json
from itertools import product

from .screen import CHOSEN, OUT, glyphs, m, run, start, v


def depart(l, d, a, n=89, x=24, t=36, p=CHOSEN):
    return run(p, start("none", n, x, l) + start("none", n, x + d, 78) * (a / m.AMP), t)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / "departure.jsonl").open("w") as f:
        for l, d, a in product(
            sorted(m.META), range(4, 11), (0.42, 0.5, 0.6, 0.7, 0.8, 0.95, 1.0)
        ):
            h = depart(l, d, a)
            out = list(glyphs(h[-1]))
            change = any(v(s) != v(l) and x < 24 + d + 32 for x, s in out)
            print(
                json.dumps([l, d, a, out, int(h[-1, :, :4].any(1).sum()), change]),
                file=f,
                flush=True,
            )
            if change:
                print(l, d, a, out, flush=True)


if __name__ == "__main__":
    main()
