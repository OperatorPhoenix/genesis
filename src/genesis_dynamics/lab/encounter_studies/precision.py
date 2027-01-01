"""Bare-rule precision control. Decimal is an independent finite replay, not an interval proof."""

from decimal import Decimal as D
from decimal import localcontext
from itertools import pairwise, product

import numpy as np

from ..runtime import require
from .audit import write
from .screen import OUT, m

N, X = 509, 252


def decimal_step(z, st):
    rows = set()
    for i in z:
        rows.update(range(i // 4 - 2, i // 4 + 3))
    q = {}
    for site in rows:
        for j in range(site * 4, site * 4 + 4):
            num = D(0)
            den = D(16) / 11
            for k in range(j * 8, j * 8 + 8):
                if st.j0[k] not in z or st.j1[k] not in z or st.j2[k] not in z:
                    continue
                p = z[st.j0[k]] * z[st.j1[k]] * z[st.j2[k]]
                num += int(st.sm_f64[k]) * p
                den += 8 * abs(p)
            u = num / den
            if abs(u) > D(1) / 1048576:
                q[j] = u - (1 if u > 0 else -1) * D(1) / 1048576
    return q


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = m.build(N)
    require((np.diff(csr.row_off) == 8).all() and (st.m_f64 == 8).all(), "bare")
    data = {}
    with localcontext() as ctx:
        ctx.prec = 80
        for a, b in product(("0.88", "0.881"), ("0.8", "0.801")):
            l = m.seed(38, N, X)
            r = m.seed(140, N, X + 3)
            f = (l * float(a) / m.AMP + r * float(b) / m.AMP).ravel()
            z = {
                int(i): int(np.sign(f[i])) * D(a if i // 4 < X + 3 else b)
                for i in np.flatnonzero(f)
            }
            row = {}
            for t in range(1, 251):
                f = st.step(f)
                z = decimal_step(z, st)
                if t < 5:
                    continue
                ids = [4 * s + j for s in (X + 2 - t, X + 1 + t) for j in range(8)]
                signs = [1 - 2 * ((k >> j) & 1) for k in (27, 177) for j in range(8)]
                exact = [z[i] * s for i, s in zip(ids, signs)]
                require(min(exact) > D(".5") and min(f[ids] * signs) > 0.5, "mask")
                if t >= 199:
                    require(len(z) == np.count_nonzero(f) == 16, "tail")
                row[t] = (f[ids].tolist(), exact)
            data[a + "," + b] = row
        result = {}
        for t in range(5, 251):
            rows = [r[t] for r in data.values()]
            d = [q for _, q in rows]
            order = sorted(range(4), key=lambda i: d[i][0])
            gap = min(d[b][j] - d[a][j] for a, b in pairwise(order) for j in range(16))
            if t >= 199:
                require(gap > 0, "order")
            result[t] = {
                "order": order,
                "min_gap": str(gap),
                "binary": len({tuple(p) for p, _ in rows}),
                "decimal": len({tuple(p) for _, p in rows}),
                "rounded": {
                    k: len({tuple(round(x, k) for x in p) for _, p in rows})
                    for k in (3, 6, 9, 12, 15)
                },
            }
        first = next(t for t in range(199, 251) if result[t]["binary"] == 1)
        require(all(result[t]["binary"] == 1 for t in range(first, 251)), "binary")
        out = {"inputs": list(data), "first": first, "counts": result}
        print(first, result[199], result[250])
        write("precision", out)


if __name__ == "__main__":
    main()
