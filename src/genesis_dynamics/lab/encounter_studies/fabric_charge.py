"""Total local defect-polynomial tests on the ordinary sign shell only."""

import json
from itertools import combinations, product

from .guide import OUT, bits, coords, history, require, step, write
from .jet_rank import rank


def shapes():
    patterns = set()
    for dx, dy in product((1, 2), repeat=2):
        rect = list(product((0, dx), (0, dy)))
        for k in range(1, 5):
            for cells in combinations(rect, k):
                x, y = map(min, zip(*cells))
                patterns.add(tuple((i - x, j - y) for i, j in cells))
    return sorted(patterns, key=lambda p: (len(p), max(max(q) for q in p), p))


def counts(points, patterns, phase=(1, 1)):
    out = {}
    for j, p in enumerate(patterns):
        x, y = p[0]
        for a, b in points:
            i, k = a - x, b - y
            if all((i + l, k + m) in points for l, m in p[1:]):
                index = 4 * j + 2 * (i % 2) + k % 2
                out[index] = (
                    out.get(index, 0)
                    + pow(phase[0], i // 2, 1009) * pow(phase[1], k // 2, 1009)
                ) % 1009
    return out


def diff(a, b):
    return {
        k: a.get(k, 0) - b.get(k, 0)
        for k in a.keys() | b.keys()
        if a.get(k, 0) != b.get(k, 0)
    }


def run():
    patterns = shapes()
    rows = []
    samples = []

    def add(seed):
        points = set(seed)
        after = coords(step(bits(points)))
        rows.append(diff(counts(points, patterns), counts(after, patterns)))
        samples.append(sorted(points))

    for p in patterns:
        for x, y in product(range(2), repeat=2):
            add([(x + i, y + j) for i, j in p])
    n = 4 * len(patterns)
    print(n, rank(rows, 1009))
    for dx, dy in product(range(1, 6), repeat=2):
        for i, j in product(range(2), repeat=2):
            add([(i, j), (i + dx, j + dy), (i + 2, j + 1)])
    for dx, dy in product(range(1, 5), repeat=2):
        for i, j in product(range(2), repeat=2):
            add([(i, j), (i - dx, j + dy), (i + 1, j + 2), (i - 1, j + 1)])
    from random import Random

    rng = Random(7526)
    for _ in range(48):
        add([pt for pt in product(range(4), repeat=2) if rng.random() < 0.5])
    print(len(rows), rank(rows, 1009))
    # Merge in a nonempty context, not extinction to ordinary vacuum.
    pair = json.loads((OUT / "plane.json").read_text())["worlds"][:2]
    a, b = [bits(w[70]) for w in pair]
    tip = bits(product((-12, -10), (7, 9)))
    base = history(b, 42)
    merges = []
    for site in sorted(coords(a ^ b ^ tip)):
        q = b ^ bits([site])
        for t in range(1, 43):
            q = step(q)
            if q == base[t]:
                merges.append([site, t])
                break
    full, minus, plus = (history(z, 42) for z in (a, a ^ tip, b ^ tip))
    mixed = [(p ^ q ^ r ^ s).bit_count() for p, q, r, s in zip(full, minus, plus, base)]
    print(merges, mixed[:22])
    require(rank(rows, 1009) == n, "density")
    # The relative-defect step commutes with even translations. Fourier
    # transform the 4x4 translates over F_1009 for period-eight weights.
    roots = [i for i in range(1, 1009) if pow(i, 4, 1009) == 1]
    for signs in product((-1, 1), repeat=5):
        table = []
        for j in range(8):
            bg = [1 if i % 8 < 4 else -1 for i in range(j - 2, j + 3)]
            l, a, x, b, r = [m * k for m, k in zip(bg, signs)]
            table.append(bg[2] * (x if l != r else l * a * b))
        require(table == table[:2] * 4, "even shift")
    spectra = []
    require(len(roots) == 4, "roots")
    data = [(set(p), coords(step(bits(p)))) for p in samples]
    for phase in product(roots, repeat=2):
        spectra.append(
            rank(
                [
                    diff(counts(p, patterns, phase), counts(q, patterns, phase))
                    for p, q in data
                ],
                1009,
            )
        )
    require(spectra == [n] * 16, "period eight")
    print(spectra)
    write(
        "fabric_charge",
        {
            "patterns": patterns,
            "rank": n,
            "blocks": spectra,
            "samples": samples,
            "merges": merges,
            "mixed": mixed,
        },
    )


if __name__ == "__main__":
    run()
