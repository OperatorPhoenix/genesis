"""Sign screens, validated against full world traces. Defect coordinates only."""

import json
from itertools import product

from ..runtime import require
from .audit import write
from .fabric import step as line_step
from .plane import N, X, Y
from .screen import OUT


def bits(z):
    return sum(1 << ((y + Y) * N + x + X) for x, y in z)


def coords(v):
    a = []
    while v:
        i = (v & -v).bit_length() - 1
        a.append((i % N - X, i // N - Y))
        v &= v - 1
    return a


mask = (1 << (N * N)) - 1
bg = bits(
    (x - X, y - Y) for x, y in product(range(N), repeat=2) if (x % 8 < 4) != (y % 8 < 4)
)


def line(q, d):
    a, b = q << d, q >> d
    l, r = a << d, b >> d
    return (q ^ ((l ^ a ^ b ^ q) & ~(l ^ r))) & mask


bx = line(bg, 1)
by = line(bg, N)


def step(z):
    return line(line(z ^ bg, 1) ^ bx ^ bg, N) ^ by


def shift(z, x, y):
    d = N * y + x
    return z << d if d >= 0 else z >> (-d)


def follow(z, t):
    h = [z]
    for _ in range(t):
        h.append(step(h[-1]))
    return h


def main():
    a, b, c, d = [
        [bits(z) for z in h]
        for h in json.loads((OUT / "plane.json").read_text())["worlds"]
    ]
    for h in (a, b, c, d):
        require(follow(h[0], 70) == h, "native parity")
    core = bits(product((-4, 0, 3), (0, 3)))
    paint = bits(product((-8, -5, 8, 11), (56, 58)))
    wake = b[50] ^ core ^ paint
    tip = bits(product((-55, -53), (52, 54)))
    require(wake & tip == tip, "tip")
    cuts = {}
    for name, erase in [
        ("none", 0),
        ("core", core),
        ("paint", paint),
        ("tip", tip),
        ("everything_except_trail", core | paint | tip),
        ("trail", wake ^ tip),
        ("wake", wake),
    ]:
        joint = follow(a[50] ^ erase, 20)
        ctrl = follow(b[50] ^ erase, 20)
        cuts[name] = [
            [
                (u ^ v) == (a[50 + i] ^ b[50 + i]),
                (u ^ v) == (c[50 + i] ^ d[50 + i]),
                (u ^ v).bit_count(),
            ]
            for i, (u, v) in enumerate(zip(joint, ctrl))
        ]
    print({k: q[-1] for k, q in cuts.items()}, flush=True)
    result = []
    for x in range(-48, -22):
        for dx in range(1, 9):
            if line_step({x, x + dx}) != {x, x + dx}:
                continue
            for y in range(41, 67, 2):
                seed = bits(product((x, x + dx), (y, y + 2)))
                if b[50] & seed or step(seed) != shift(seed, 0, -2):
                    continue
                z = b[50] | seed
                first = None
                for t in range(1, 21):
                    z = step(z)
                    if first is None and z ^ b[50 + t] != shift(seed, 0, -2 * t):
                        first = t
                if first is None:
                    continue
                diff = z ^ b[70]
                clean = diff.bit_count() == 4 and not diff & b[70]
                vel = []
                if clean:
                    vel = [
                        (i, j)
                        for i, j in product((-2, 0, 2), repeat=2)
                        if (i, j) != (0, -2) and shift(diff, i, j) == step(diff)
                    ]
                result.append(
                    [
                        x,
                        dx,
                        y,
                        first,
                        diff.bit_count(),
                        vel,
                        coords(diff) if clean else None,
                    ]
                )
    print(len(result), [q for q in result if q[5]][:5])
    write("trail", {"cuts": cuts, "screen": result})


if __name__ == "__main__":
    main()
