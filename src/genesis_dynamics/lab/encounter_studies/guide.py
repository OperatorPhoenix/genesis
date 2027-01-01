"""Native periodic guide tests and extended sign trajectory. No interventions in the direct pair."""

import json
from collections import Counter
from itertools import product

import numpy as np

from ..runtime import require
from .audit import write
from .plane import build
from .screen import OUT


def shape(x, k):
    y = (k if abs(k) == 3 else -9) - x
    q = {(x, y)}
    if k >= 30:
        q.update([(x, y + 2), (x + 2, y)])
    if k == 50:
        q.update([(x + 2, y + 2), (x + 2, y + 4)])
    return q


def native():
    n = 72
    _, st = build(n)
    b = np.where(np.arange(n) % 8 < 4, 1, -1)
    vac = b[:, None] * b[None, :]
    guide = vac.copy()
    for x in range(1, n, 2):
        for d in (-1, 1):
            guide[(d - x) % n, x] *= -1

    def frame(base, q):
        v = base.copy()
        for x, y in q:
            v[y % n, x % n] *= -1
        return v

    rng = np.random.default_rng(876)
    rows = []
    for k, base in product((-3, 3, 30, 50), (guide, vac)):
        z = np.zeros((n, n, 4))
        z[:, :, 0] = frame(base, shape(1, k)) * (
            0.4434929834323936 + rng.uniform(-0.0099, 0.0099, (n, n))
        )
        for i in range(1, 41):
            for _ in range(4):
                z = st.step(z.ravel()).reshape(z.shape)
            equal = np.array_equal(
                np.sign(z[:, :, 0]), frame(base, shape(1 - 2 * i, k))
            )
            require(equal == (base is guide), "dependence")
            if not equal:
                break
        rows.append([k, base is guide, i, equal])
    return rows


N = 512
X, Y = 256, 160


def bits(z):
    return sum(1 << ((y + Y) * N + x + X) for x, y in z)


def coords(v):
    i = np.flatnonzero(
        np.unpackbits(
            np.frombuffer(v.to_bytes(N * N // 8, "little"), dtype="uint8"),
            bitorder="little",
        )
    )
    return set(zip((i % N - X).tolist(), (i // N - Y).tolist()))


mask = (1 << (N * N)) - 1
stripe = sum(1 << i for i in range(N) if i % 8 >= 4)
bg = sum(
    (stripe if j % 8 < 4 else stripe ^ ((1 << N) - 1)) << (N * j) for j in range(N)
)


def line(q, d):
    a, b = q << d, q >> d
    l, r = a << d, b >> d
    return (q ^ ((l ^ a ^ b ^ q) & ~(l ^ r))) & mask


bx = line(bg, 1)
by = line(bg, N)


def step(z):
    return line(line(z ^ bg, 1) ^ bx ^ bg, N) ^ by


def shift(q, u, v):
    i = N * v + u
    return q << i if i >= 0 else q >> (-i)


def history(z, n):
    h = [z]
    for _ in range(n):
        h.append(step(h[-1]))
    return h


def main():
    rows = native()
    print(rows, flush=True)
    pair = json.loads((OUT / "plane.json").read_text())["worlds"][:2]
    a, b = [history(bits(p[0]), 128) for p in pair]
    require(
        all(bits(q) == z for h, p in zip((a, b), pair) for q, z in zip(p, h)), "direct"
    )
    diff = [x ^ y for x, y in zip(a, b)]
    tip = bits(product((-12, -10), (7, 9)))
    debris = coords(diff[70] ^ tip)
    require(len(debris) == 104, "debris")

    def classify(seed):
        p = history(b[70] ^ bits(seed), 42)
        h = [x ^ y for x, y in zip(p, b[70:])]
        if not h[-1]:
            return "erased"
        if not h[-2]:
            return "other"
        x, y = min(coords(h[-1]))
        i, j = min(coords(h[-2]))
        if not all(shift(q, x - i, y - j) == r for q, r in zip(h[-11:-1], h[-10:])):
            return "other"
        if all(step(q) == r for q, r in zip(h[-11:-1], h[-10:])):
            return "free"
        return "guide"

    counts = Counter(classify([s]) for s in debris)
    print(counts, flush=True)
    direct = []
    free = []
    sets = [coords(z) for z in diff]
    for t in range(70, 119):
        active = sets[t]
        for x, y in active:
            if x % 2 and x + y in (-3, 3, -9):
                for k in [x + y] if x + y != -9 else [30, 50]:
                    p = shape(x, k)
                    if p <= active and all(
                        shape(x - 2 * u, k) <= sets[t + u] for u in range(1, 11)
                    ):
                        direct.append([t, x, k])
            if not all((x + i, y + j) in active for i, j in ((2, 0), (0, 2), (2, 2))):
                continue
            s = bits(product((x, x + 2), (y, y + 2)))
            v, w = (2 if x % 2 == 0 else -2), (2 if y % 2 == 0 else -2)
            if any(
                (x + i, y + j) in active
                for i, j in product(range(-4, 7), repeat=2)
                if (i, j) not in ((0, 0), (2, 0), (0, 2), (2, 2))
            ):
                continue
            if s & b[t] or step(s) != shift(s, v, w):
                continue
            p = s
            for u in range(1, 11):
                p = shift(p, v, w)
                if (
                    p & a[t + u] != p
                    or p & b[t + u]
                    or step(a[t + u - 1] ^ shift(p, -v, -w)) != a[t + u] ^ p
                ):
                    break
            else:
                free.append([t, x, y, v, w])
    factual = []
    for t, x, k in direct:
        p = bits(shape(x, k))
        for u in range(10):
            q = shift(p, -2, 2)
            if (
                step(a[t + u] ^ p) != a[t + u + 1] ^ q
                or step(b[t + u] ^ p) != b[t + u + 1] ^ q
                or step(p) == q
            ):
                break
            p = q
        else:
            factual.append([t, x, k])
    jets = {}
    for t, x, y, v, w in free:
        jets.setdefault((x - v * t, y - w * t, v, w), [t, x, y, v, w])
    for t, x, y, v, w in jets.values():
        p = bits(product((x, x + 2), (y, y + 2)))
        for i in range(t, 128):
            q = shift(p, v, w)
            require(
                step(p) == q
                and step(a[i] ^ p) == a[i + 1] ^ q
                and q & a[i + 1] == q
                and not q & b[i + 1],
                "shed",
            )
            p = q
    require(len(jets) == 4, "jets")
    # Native replay from a sign snapshot with fresh magnitudes. Discard a halo
    # of two sites per generation on each side of this bounded patch.
    n = 112
    _, st = build(n)

    def tile(q):
        xs, ys = np.meshgrid(np.arange(-184, -72), np.arange(-16, 96))
        bg = np.where((xs % 8 < 4) == (ys % 8 < 4), 1, -1)
        for x, y in coords(q):
            if -184 <= x < -72 and -16 <= y < 96:
                bg[y + 16, x + 184] *= -1
        return bg

    for remove in (False, True):
        z = np.zeros((n, n, 4))
        for t in range(109, 122):
            wanted = a[t]
            if remove:
                for x, y, v, w in jets:
                    wanted ^= bits(
                        product((x + t * v, x + t * v + 2), (y + t * w, y + t * w + 2))
                    )
            q = tile(wanted)
            if t == 109:
                z[:, :, 0] = q * (
                    0.4434929834323936
                    + np.random.default_rng(179).uniform(-0.0099, 0.0099, (n, n))
                )
            else:
                for _ in range(4):
                    z = st.step(z.ravel()).reshape(z.shape)
            require(
                np.array_equal(np.sign(z[24:-24, 24:-24, 0]), q[24:-24, 24:-24]),
                "native local",
            )
    print(len(factual), factual[:4], list(jets.values()), flush=True)
    write(
        "guide",
        {
            "native": rows,
            "native_patch": [109, 121],
            "alone": dict(counts),
            "shape_matches": direct,
            "verified": factual,
            "free": free,
            "jets": list(jets.values()),
        },
    )


if __name__ == "__main__":
    main()
