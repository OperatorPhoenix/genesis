"""Late continuation of a selected preparation. Compare local turn and slow modulation."""

import numpy as np

from .pair_clocks import mix, require, step, trial, write


def run():
    iso = trial(0, 2, 6144)
    print("isolated phase 2", iso["history"][-1], flush=True)
    end = 12288
    n = end + 256
    j = np.arange(n) - n // 2
    q = mix(n, 24, 2)
    rows = []
    for t in range(end + 1):
        r, s, h, a, b = q
        require(
            max(abs(a).max(), abs(b).max()) < 1.19
            and min(r.min(), s.min()) > 0.01
            and not (h[:2].any() or h[-2:].any()),
            "guard",
        )
        if t % 16 == 0:
            p = (a * a + b * b).sum(0)
            p.sum()
            row = []
            for center in (0, 24):
                ix = abs(j - center) <= 8
                mass = p[ix].sum()
                row.append(
                    [
                        mass,
                        j[ix] @ p[ix] / mass,
                        *a[:, center + n // 2],
                        h[center + n // 2],
                    ]
                )
            rows.append(
                [
                    t,
                    *row[0],
                    *row[1],
                    p[abs(j - 12) <= 2].sum(),
                    p[(j < -16) | (j > 40)].sum(),
                ]
            )
        q = step(q)
    print(rows[-1], flush=True)
    write("pair_late", {"iso": iso, "series": np.array(rows).tolist()})


def longer():
    rows = []
    for d, t, side in ((24, 2, 0), (24, 2, 24), (0, 0, 0), (0, 2, 0)):
        row = trial(d, t, 12288, side=side)
        print(d, t, side, row["history"][-1], flush=True)
        rows.append(row)
        write("pair_long_kicks", {"rows": rows})


if __name__ == "__main__":
    import sys

    if "--kicks" in sys.argv:
        longer()
    else:
        run()
