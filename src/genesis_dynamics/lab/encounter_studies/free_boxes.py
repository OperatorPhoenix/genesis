"""Finite free two-slot joint read ranks on translated cubes in Z^3."""

from itertools import combinations_with_replacement, product

import numpy as np

from .clock_word import P, inv, pivots, require, write


def panels(side, c):
    n = side**3
    sh = (side + 20,) * 3
    pair = np.zeros((*sh, 2 * n), dtype=np.int64)
    ix = np.indices(sh).reshape(3, -1).T - 10
    cube = tuple(slice(10, 10 + side) for _ in range(3))
    pair[cube] = np.eye(n, 2 * n, dtype=np.int64).reshape((side,) * 3 + (2 * n,))
    u, v = pair, np.roll(pair, n, -1)
    tests = []
    for gap in range(1, 11):
        u, v = (
            v,
            (
                (2 * v + sum(np.roll(v, h, i) for i, h in product(range(3), (-1, 1))))
                * (c * inv(8))
                - u
            )
            % P,
        )
        rows = np.concatenate((u.reshape(-1, 2 * n), v.reshape(-1, 2 * n)))
        non = np.flatnonzero(np.any(rows, axis=1))
        sites = ix[non % len(ix)]
        rows = rows[non]
        # Early full column rank certificate from a subset. Fall back to all rows.
        order = np.random.default_rng(gap).permutation(len(rows))
        shifts = {
            tuple(reversed(t))
            for t in combinations_with_replacement(range(side + 1), 3)
        }
        shifts.add((gap, 0, 0))
        for d in sorted(shifts):
            outside = np.any((sites < d) | (sites >= np.array(d) + side), axis=1)
            ids = order[outside[order]]
            size = 3 * n
            rank = len(pivots(rows[ids[:size]].T))
            if rank < 2 * n and len(ids) > size:
                rank = len(pivots(rows[ids].T))
            miss = 2 * n - rank
            tests.append([gap, list(d), 2 * n + rank, miss])
            if gap >= side:
                require(
                    miss == int(gap == side and side % 2 and d == (0, 0, 0)),
                    "diameter cutoff",
                )
            if side == 3 and gap == 2 and d == (2, 0, 0):
                require(miss == 2, "shifted control")
    print(side, c, len(tests), sum(row[-1] > 0 for row in tests))
    return {"side": side, "coefficient": c, "tests": tests}


if __name__ == "__main__":
    data = [panels(side, c) for side in range(1, 5) for c in (1, 2)]
    require(
        all(data[i]["tests"] == data[i + 1]["tests"] for i in range(0, len(data), 2)),
        "free block agreement",
    )
    write(
        "free_boxes",
        {
            "prime": P,
            "data": data,
            "scope": "Two scalar slots per site, c P recurrence, translations in lattice units. Rows gap, displacement, joint rank, deficiency mod prime.",
        },
    )
