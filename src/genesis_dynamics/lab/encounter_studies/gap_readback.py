"""Diagnostic clean read. Write with no reader. Transplant only central residual."""

import numpy as np

from .gap_reader import (
    CUT,
    END,
    J,
    N,
    compare,
    inject,
    packet,
    propagate,
    replace,
    require,
    rule,
    start,
    wave,
    write,
)


def run():
    csr, st = rule(N, "base")
    left = packet(-25, 20) * 0.004
    right = np.stack([-left[1, (-J + N // 2) % N], left[0, (-J + N // 2) % N]])
    v = start(N)
    inject(v, packet(-82, 18) * 0.0005, 1.0)
    base, _ = propagate(st, v, 0, CUT)
    reader = wave(base[:, :8])
    reader[:, (J - CUT // 2) % 2 != 0] = 0
    inner = abs(J) <= 8
    rows = {}
    for label, w in (("blank", 0 * left), ("L", left), ("R", right)):
        v = start(N)
        inject(v, w, 1.0)
        raw, _ = propagate(st, v, 0, CUT)
        for mode in ("both",) if label == "blank" else ("both", "medium", "source"):
            v = base.copy()
            if mode != "source":
                v[inner] = raw[inner]
            b = wave(base[:, 8:16])
            if mode != "medium":
                b[:, inner] = wave(raw[:, 8:16])[:, inner]
            replace(v, 0, reader)
            replace(v, 8, b)
            _, x = propagate(st, v, CUT, END)
            if label == "blank":
                ref = x
            if label == "L" and mode == "both":
                saved = x
            if label == "R" and mode == "both":
                rows["LR"] = compare(saved, x).tolist()
            d = compare(x, ref)
            require(d[0, 0] < 1e-11 and abs(x[:, 2:4]).max() < 1e-12, "reset")
            print(label, mode, d[0], d[-1], flush=True)
            rows[label + mode] = d.tolist()
    write("gap_readback", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    run()
