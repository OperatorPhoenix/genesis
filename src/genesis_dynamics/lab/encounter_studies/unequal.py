"""Collision at unequal starting strengths. No forcing after tick zero."""

import json

import numpy as np

from .follow import chains
from .screen import CHOSEN, OUT, glyphs, m, run, start, v


def launch(l, r, d, a, n=65, x=28, t=20, p=CHOSEN):
    return run(p, start("none", n, x, l) + start("none", n, x + d, r) * (a / m.AMP), t)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rng = np.random.default_rng(19424)
    pool = sorted(m.META)
    with (OUT / "unequal.jsonl").open("w") as f:
        for _ in range(30000):
            l, r = map(int, rng.choice(pool, 2))
            d = int(rng.choice([3, 4, 5, 6]))
            a = float(rng.uniform(0.42, 0.81))
            h = launch(l, r, d, a)
            out = [(x, s) for x, s in glyphs(h[-1]) if v(s) not in (v(l), v(r))]
            paths = [
                [sorted(chains(h, k).get(x, ())) for k in (0.5, 0.1, 0)] for x, s in out
            ]
            print(
                json.dumps([l, r, d, a, out, paths, int(h[-1, :, :4].any(1).sum())]),
                file=f,
            )
            if any(len(y[-1]) == 1 or y[0] for y in paths):
                print(l, r, d, a, out, paths, flush=True)


if __name__ == "__main__":
    main()
