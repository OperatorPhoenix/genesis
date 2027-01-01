"""Coefficient census on the homogeneous two-bank family. Integer arithmetic."""

from collections import Counter
from itertools import product
from math import prod

from .capacity import OUT, require, write


def matrices(values):
    return product(values, repeat=4)


def mul(a, b):
    return tuple(a[i] * b[j] + a[i + 1] * b[j + 2] for i in (0, 2) for j in (0, 1))


def ortho(a, d):
    x, y, z, w = a
    return x * x + z * z == d * d and y * y + w * w == d * d and x * y + z * w == 0


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    # Each entry in the polynomial product before division by ten
    # has absolute coefficient bounds 16,32,16. The Gram coefficients
    # cannot carry between digits after clearing denominators.
    bounds = (16, 32, 16)
    limits = [
        2
        * sum(
            a * b
            for i, a in enumerate(bounds)
            for j, b in enumerate(bounds)
            if i + j == k
        )
        + (100, 0, 200, 0, 100)[k]
        for k in range(5)
    ]
    H = 65536
    require(max(limits) < H, "digits")
    alphabet = (-1, 0, 1)
    weights = Counter(6 * i + 2 * j for i, j in product(alphabet, repeat=2))
    linear = Counter(i + j for i, j in product(alphabet, repeat=2))
    first = {}
    for W in matrices(weights):
        for f in matrices(alphabet):
            if ortho(mul(f, W), 10):
                first.setdefault(f, []).append(W)
    require(
        all(ortho(f, 1) and all(ortho(w, 10) for w in ws) for f, ws in first.items()),
        "factor",
    )
    logs = []
    for f, ws in first.items():
        for b in matrices(linear):
            for c in matrices(alphabet):
                num = tuple(x * H**2 + y * H + z for x, y, z in zip(f, b, c))
                d2 = num[0] ** 2 + num[2] ** 2
                for g in alphabet:
                    if d2 != (H**2 + g) ** 2 or not ortho(num, H**2 + g):
                        continue
                    rel = mul((f[0], f[2], f[1], f[3]), b)
                    if rel == (0, 0, 0, 0):
                        require(c == tuple(g * i for i in f), "constant")
                    else:
                        require(
                            g == 1
                            and c == tuple(-i for i in f)
                            and rel in ((0, -2, 2, 0), (0, 2, -2, 0)),
                            "rotation",
                        )
                    for w in ws:
                        require(ortho(mul(num, w), 10 * (H**2 + g)), "direct")
                        a = mul(f, w)
                        logs.append(
                            {
                                "w": w,
                                "f": f,
                                "b": b,
                                "c": c,
                                "g": g,
                                "turn": rel[2] // 2,
                                "reversing": a[0] * a[3] < a[1] * a[2],
                                "multiplicity": prod(linear[i] for i in b),
                            }
                        )
    print(
        len(first),
        sum(map(len, first.values())),
        len(logs),
        Counter((s["g"], s["turn"], s["reversing"]) for s in logs),
        sum(v["multiplicity"] for v in logs),
    )
    write("sign_family", {"bounds": limits, "solutions": logs})


if __name__ == "__main__":
    run()
