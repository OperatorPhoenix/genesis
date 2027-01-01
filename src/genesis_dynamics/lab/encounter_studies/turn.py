"""Small packet census at the written trail. Four defects, constant free velocity."""

import json
from itertools import product

from .audit import write
from .screen import OUT
from .trail import bits, coords, line_step, shift, step


def axes(start):
    for x, d in product(range(start, start + 32), range(1, 9)):
        q = {x, x + d}
        for v in (-2, 0, 2):
            if line_step(q) == {i + v for i in q}:
                yield q, v


def main():
    b = [bits(z) for z in json.loads((OUT / "plane.json").read_text())["worlds"][1]]
    count = 0
    changed = 0
    hits = []
    for (xs, u), (ys, v) in product(axes(-52), axes(14)):
        if not (u or v):
            continue
        p = bits(product(xs, ys))
        if p & b[50] or step(p) != shift(p, u, v):
            continue
        count += 1
        z = b[50] | p
        first = None
        for t in range(1, 21):
            z = step(z)
            if first is None and z ^ b[50 + t] != shift(p, u * t, v * t):
                first = t
        if first is None:
            continue
        changed += 1
        q = z ^ b[70]
        if q.bit_count() != 4 or q & b[70]:
            continue
        for i, j in product((-2, 0, 2), repeat=2):
            if (i, j) in ((0, 0), (u, v)) or step(q) != shift(q, i, j):
                continue
            hits.append([coords(p), u, v, first, coords(q), i, j])
    print(count, changed, len(hits), hits[:3])
    write("turn", {"count": count, "changed": changed, "hits": hits})


if __name__ == "__main__":
    main()
