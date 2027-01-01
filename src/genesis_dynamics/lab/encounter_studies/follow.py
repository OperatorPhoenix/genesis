"""Continuous spatial ancestry tests on all changes flagged by the near screen."""

import json

import numpy as np

from .screen import OUT, case, glyphs, v


def chains(h, floor):
    # All strong bonds including transient masks. Speed locality permits at most one site per tick.
    roots = {
        int(x): {int(x)}
        for x in np.flatnonzero(
            (abs(h[0, :-1, :4]).min(1) > floor) & (abs(h[0, 1:, :4]).min(1) > floor)
        )
    }
    for z in h[1:]:
        a = abs(z[:, :4]).min(1) > floor
        roots = {
            int(x): set().union(*(roots.get(int(x) + j, set()) for j in range(-1, 2)))
            for x in np.flatnonzero(a[1:] & a[:-1])
        }
    return roots


def main():
    rows = []
    for d in (2, 3, 4):
        for line in (OUT / f"contact{d}.jsonl").read_text().splitlines():
            l, r, out, _, change = json.loads(line)
            if not change and not any(v(s) not in (v(l), v(r)) for x, s in out):
                continue
            h = case(l, r, d, 201, 90, 72)
            for x, s in glyphs(h[-1]):
                if v(s) in (v(l), v(r)):
                    continue
                roots = [sorted(chains(h, f).get(x, ())) for f in (0.5, 0.1, 0)]
                rows.append([l, r, d, x, s, roots])
                if roots[-1]:
                    print(rows[-1], flush=True)
    (OUT / "follow.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    main()
