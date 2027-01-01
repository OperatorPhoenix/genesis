"""Full E14 equality checks at t3 across recurrent phase preparations."""

from itertools import product

import numpy as np

from ..kernel import law
from ..runtime import require
from ..search import medium
from .audit import advance, write
from .screen import CHOSEN, OUT, m, run, start


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    pool = []
    for l, r in product(sorted(m.META), repeat=2):
        a, b = (0, l), (5, r)
        for _ in range(2):
            a, b = advance(*a), advance(*b)
            if b[0] - a[0] < 3:
                break
        else:
            if b[0] - a[0] == 3 and advance(*b)[0] - advance(*a)[0] == 1:
                pool.append((l, r))
    rows = []
    for u, v in [(m.AMP, 0.56), (m.AMP, m.AMP)]:
        banks = [{} for _ in range(3)]
        for l, r in pool:
            z = start("none", 49, 20, l) * (u / m.AMP) + start("none", 49, 25, r) * (
                v / m.AMP
            )
            h = run(CHOSEN, z, 3)
            sites = np.flatnonzero(h[3, :, :4].any(1))
            require(len(sites) >= 2, "outer")
            for bank, values in zip(banks, [h[3, sites[0] + 1, :4], h[3, :, :4], h[3]]):
                key = (values + 0.0).tobytes()
                bank.setdefault(key, []).append([l, r])
        counts = [len(b) for b in banks]
        rows.append(
            {
                "inputs": len(pool),
                "a": u,
                "b": v,
                "counts": counts,
                "duplicates": [[q for q in b.values() if len(q) > 1] for b in banks],
            }
        )
        print(len(pool), counts, rows[-1]["duplicates"][-1][:2])
    require([r["counts"][-1] for r in rows] == [1024, 896], "census")
    csr, _ = medium(CHOSEN, 49)
    exact = []
    for l, r in ((3, 175), (89, 108)):
        z = np.sign(start("none", 49, 20, l) + start("none", 49, 25, r)) * 0.875
        frames = [np.pad(z, ((0, 0), (0, 2))).ravel().tolist()]
        for _ in range(3):
            frames.append(law.step_exact_fraction(csr, frames[-1]))
        exact.append(frames)
    equal = [a == b for a, b in zip(*exact)]
    require(equal == [False, False, False, True], "exact merger")
    rows.append(
        {
            "masks": [[3, 175], [89, 108]],
            "equal": equal,
            "initial": "7/8",
            "nonzero": {i: str(x) for i, x in enumerate(exact[0][-1]) if x},
        }
    )
    write("mergers", rows)


if __name__ == "__main__":
    main()
