"""Outward dyadic enclosures for the sampled sector entries. No random redraw."""

import numpy as np

from .capacity import CENTER, rotation, write

S = 1 << 160
T = S >> 20


def push(z):
    result = []
    # Within each bank all copies have identical rows, including t=0.
    for row, count in BANKS:
        sl = su = dl = du = 0
        for sign, w, ids in row:
            l, h = z[ids[0]]
            if len(ids) == 2:
                a, b = z[ids[1]]
                v = (l * a, l * b, h * a, h * b)
                l = min(v) // S
                h = -(-max(v) // S)
            l *= w
            h *= w
            sl += min(sign * l, sign * h)
            su += max(sign * l, sign * h)
            dl += max(0, l, -h)
            du += max(-l, h)
        dl = dl * 11 + 16 * S
        du = du * 11 + 16 * S
        lo = sl * 11 * S // (du if sl >= 0 else dl)
        hi = -((-su * 11 * S) // (dl if su >= 0 else du))
        result.extend(
            [(max(0, lo - T) + min(0, lo + T), max(0, hi - T) + min(0, hi + T))] * count
        )
    return result


ROWS = rotation()
BANKS = [(ROWS[i], 2 if i < 8 else 4) for i in (0, 2, 4, 6, 8, 12, 16, 20)]


def inside(z):
    for u, div, scale in ((z[:8:2], 10, 10), (z[8::4], 5, 100)):
        low = high = 0
        for j in (0, 2):
            a = u[j][0] - u[j + 1][1]
            b = u[j][1] - u[j + 1][0]
            low += max(0, a, -b) ** 2
            high += max(-a, b) ** 2
        floor = min(v[0] for v in u)
        if floor <= 0 or low * scale**2 < S * S or (floor * div) ** 2 < high:
            return False
        if any((u[j][1] + u[j + 1][1]) ** 2 > 4 * low for j in (0, 2)):
            return False
    return True


def run():
    rng = np.random.default_rng(91842)
    results = {}
    for name in ("box", "positive", "signed"):
        counts = [0] * 65
        zero = 0
        for _ in range(2048):
            v = rng.uniform(-1, 1, 24)
            if name == "box":
                v = np.array(CENTER, float) + v * 1e-4
            if name == "positive":
                v = abs(v)
            z = []
            for val in v:
                a, b = float(val).as_integer_ratio()
                z.append((a * S // b, -(-a * S // b)))
            for t in range(1, 65):
                z = push(z)
                if inside(z):
                    counts[t] += 1
                    break
                if all(l == h == 0 for l, h in z):
                    zero += 1
                    break
        results[name] = {"entry": counts, "zero": zero}
        print(name, counts[1], sum(counts), zero, flush=True)
    write("angle_bounds", results)


if __name__ == "__main__":
    run()
