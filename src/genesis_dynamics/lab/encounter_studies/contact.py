"""All ordered recurrent mask pairs at three small separations."""

import json
from itertools import product

from .screen import OUT, case, glyphs, m, v


def main(d=2):
    OUT.mkdir(parents=True, exist_ok=True)
    with (OUT / f"contact{d}.jsonl").open("w") as f:
        for l, r in product(sorted(m.META), repeat=2):
            h = case(l, r, d, 55, 22, 16)
            out = list(glyphs(h[-1]))
            change = (
                len(out) == 2
                and out[1][0] - out[0][0] >= 4
                and sorted(v(s) for x, s in out) != sorted([v(l), v(r)])
            )
            print(
                json.dumps([l, r, out, int(h[-1, :, :4].any(1).sum()), change]),
                file=f,
                flush=True,
            )
            if change:
                print(d, l, r, out, flush=True)


if __name__ == "__main__":
    for gap in (3, 4, 2):
        main(gap)
