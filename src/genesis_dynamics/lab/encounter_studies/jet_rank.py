"""Finite ring diagnostic only. No translation tying of quadratic coefficients."""

from itertools import combinations, combinations_with_replacement

import numpy as np

from .flash_rank import F, require, totals


def grams(n):
    eye = np.eye(2 * n, dtype=np.int64)
    L, R = np.roll(eye, 2, axis=0), np.roll(eye, -2, axis=0)
    S = 3 * (R - L)
    V = -S.copy()
    V[::2] -= 8 * R[1::2]
    V[1::2] = S[1::2] + 8 * L[::2]
    matrices = [200 * eye, V.T @ V + S.T @ S + 64 * eye, -V.T @ S - S.T @ V]
    z = np.array(
        [F(int(x), 11) for x in np.random.default_rng(n).integers(-11, 12, 2 * n)],
        object,
    )
    require(
        (200 * totals(z.reshape(n, 2).T) == [z @ m @ z for m in matrices]).all(),
        "current",
    )
    return matrices


def system(n, radius):
    forms = grams(n)
    eq = [{} for _ in forms]
    count = 0
    for i in range(2 * n):
        local = sorted(
            {(i - i % 2 + k) % (2 * n) for k in range(-2 * radius, 2 * radius + 2)}
        )
        for a, b in combinations_with_replacement(local, 2):
            for form, rows in zip(forms, eq):
                for j in np.flatnonzero(form[i]):
                    key = tuple(sorted((a, b, int(j))))
                    rows.setdefault(key, {})[count] = int(form[i, j])
            count += 1
    return count, [sorted(q.values(), key=len) for q in eq]


def rank(rows, p):
    basis = {}
    for row in rows:
        row = {k: v % p for k, v in row.items() if v % p}
        while row:
            j = min(row)
            c = row.pop(j)
            if j not in basis:
                inv = pow(c, -1, p)
                basis[j] = {k: v * inv % p for k, v in row.items()}
                break
            for k, v in basis[j].items():
                t = (row.get(k, 0) - c * v) % p
                if t:
                    row[k] = t
                else:
                    row.pop(k, None)
    return len(basis)


def scan(n, radius, p):
    cols, eq = system(n, radius)
    null = {}
    for size in range(1, 4):
        for ids in combinations(range(3), size):
            label = "".join("NEP"[i] for i in ids)
            null[label] = cols - rank((row for i in ids for row in eq[i]), p)
    print(n, radius, p, cols, null, flush=True)
    return {"n": n, "radius": radius, "prime": p, "columns": cols, "null": null}
