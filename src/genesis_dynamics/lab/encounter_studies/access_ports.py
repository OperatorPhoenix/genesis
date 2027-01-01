"""Fixed decoder versus a paired difference. No adaptive port or polarity."""

import numpy as np

from ..kernel import law
from .access import OUT, advance, build, m, require, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 576
    x = n // 2
    csr, st = build(n)
    a = np.full((n, 4), 0.88)
    b = a.copy()
    b[x, 1] *= -1
    witness = []
    for v in (a, b):
        y = advance(st, v)
        check = np.asarray(law.step_exact_fraction(csr, v.ravel()), float)
        require(abs(check - y.ravel()).max() < 1e-13, "oracle")
        witness.append(float(y[x + 2, 3]))
    require(abs(witness[0] - witness[1]) > 0.2, "radius")
    rows = []
    for seed in range(32):
        rng = np.random.default_rng(194240 + seed)
        for kind in ("jitter", "random"):
            a = m.seed(111, n, x)
            if kind == "random":
                a[x : x + 2] = rng.uniform(-1, 1, (2, 4))
            else:
                a[x : x + 2] *= rng.uniform(0.95, 1.05, (2, 4))
            a[x, 3] = -abs(a[x, 3])
            b = a.copy()
            b[x, 3] *= -1
            margins = []
            for t in range(1, 129):
                a, b = advance(st, a), advance(st, b)
                require(not a[[0, -1]].any() and not b[[0, -1]].any(), "edge")
                if t >= 16:
                    margins.append(min(-a[x + t, 3] - 0.5, b[x + t, 3] + 0.5))
            rows.append({"kind": kind, "seed": seed, "margin": float(min(margins))})
    print(
        witness,
        [
            (kind, sum(r["margin"] > 0 for r in rows if r["kind"] == kind))
            for kind in ("jitter", "random")
        ],
    )
    write("access_ports", {"csr": csr.csr_sha256, "radius": witness, "rows": rows})


if __name__ == "__main__":
    main()
