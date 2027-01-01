"""Nested reader and writer class budgets on the autonomous left run."""

import numpy as np

from .gap_reader import (
    CUT,
    END,
    J,
    N,
    inject,
    packet,
    propagate,
    require,
    rule,
    start,
    write,
)


def run():
    csr, st = rule(N, "base")
    v = start(N)
    inject(v, packet(-25, 20) * 0.004 + packet(-82, 18) * 0.0005, 1.0)
    _, x = propagate(st, v, 0, END)
    rows = []
    for label, index in (("reader", 0), ("writer", 2)):
        z = x[:, index : index + 2]
        norm = np.sum(z[0] ** 2)
        p = (z**2).sum(1) / norm
        flux = (z[::2, 0] ** 2 - np.roll(z[::2, 1] ** 2, -1, axis=1)) / norm
        require(abs(p.sum(1) - 1).max() < 1e-8, "class")
        for r in (4, 8, 16, 24, 32, 48):
            total = p[:, abs(J) <= r].sum(1)
            outward = flux[:-1, N // 2 + r] - flux[:-1, N // 2 - r - 1]
            balance = float(abs(np.diff(total[::2]) + outward).max())
            require(balance < 1e-9, "continuity")
            peak = 2 * int(total[::2].argmax())
            export = float(outward[peak // 2 :].sum())
            rows.append(
                {
                    "label": label,
                    "r": r,
                    "peak": peak + 1,
                    "total": float(total[peak]),
                    "cut": float(total[CUT - 1]),
                    "late": float(total[-1]),
                    "floor": float(total[CUT - 1 :].min()),
                    "export": export,
                    "error": balance,
                }
            )
            print(label, r, peak + 1, total[peak], total[-1], export)
    write("gap_survival", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    run()
