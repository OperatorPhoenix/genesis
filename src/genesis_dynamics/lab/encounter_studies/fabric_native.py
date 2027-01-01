"""Factual launch through shedding. A vectorized one-live-register specialization checked against native CSR."""

import json
from itertools import product

import numpy as np

from .guide import bits, coords, history
from .plane import N, X, Y
from .units import OUT, A, require, write


def shrink(z):
    return np.sign(z) * np.maximum(abs(z) - 2**-20, 0)


def unary(z):
    return shrink(8 * z / (16 / 11 + 8 * abs(z)))


def cubic(z, axis):
    l, a, b, r = [np.roll(z, k, axis=axis) for k in (2, 1, -1, -2)]
    common = (4 * z * z + 2 * a * a + 2 * b * b) * z
    left = 8 * l * a * b
    right = 8 * a * b * r
    cross = 8 * l * z * r
    return shrink(
        (common + left + right - cross)
        / (16 / 11 + abs(common) + abs(left) + abs(right) + abs(cross))
    )


def generation(z):
    return cubic(unary(cubic(unary(z), 1)), 0)


def vacuum(x, y):
    return np.where((x[None, :] % 8 < 4) == (y[:, None] % 8 < 4), 1.0, -1.0)


def frame(z):
    v = np.zeros((*z.shape, 4))
    v[:, :, 0] = z
    return v


def advance(st, v):
    for _ in range(4):
        v = st.step(v.ravel()).reshape(v.shape)
    require(not v[:, :, 1:].any(), "phase")
    return v


def shell():
    d = 0.0
    for q in product((-1, 1), repeat=5):
        l, a, x, b, r = q
        raw = (
            4 * x**3
            + 2 * a * a * x
            + 2 * x * b * b
            + 8 * l * a * b
            + 8 * a * b * r
            - 8 * l * x * r
        )
        require(raw == 16 * (x if l != r else l * a * b), "all signs")
        d = max(d, float(abs(cubic(unary(np.array(q) * A), 0)[2] - A * raw / 16)))
    return d


def run():
    w = json.loads((OUT / "plane.json").read_text())["worlds"][0]
    jets = json.loads((OUT / "guide.json").read_text())["jets"]
    expected = history(bits(w[0]), 128)
    # Tile the exact initial plane noise. Embed each initial defect only once.
    x, y = np.arange(-304, 304), np.arange(-304, 416)
    vac = vacuum(x, y)
    noise = np.random.default_rng(17).uniform(-0.0099, 0.0099, (N, N))
    z = vac * (0.4434929834323936 + noise[np.ix_((y + Y) % N, (x + X) % N)])
    for i, j in w[0]:
        z[j - y[0], i - x[0]] *= -1
    errors = []
    seen = []
    for t in range(129):
        iy, ix = np.where(z * vac < 0)
        require(
            set(zip(x[ix].tolist(), y[iy].tolist())) == coords(expected[t]), "factual"
        )
        errors.append(float(abs(abs(z) - A).max()))
        if t in (0, 1, 5, 20, 70, 103, 109, 128):
            print(t, errors[-1], len(ix), flush=True)
        if t == 109:
            patch = z[-16 - y[0] : 96 - y[0], -184 - x[0] : -72 - x[0]].copy()
        if t >= 109:
            sites = [
                (i + (t - start) * vx + dx, j + (t - start) * vy + dy)
                for start, i, j, vx, vy in jets
                for dx, dy in product((0, 2), repeat=2)
            ]
            require(
                len(set(sites)) == 16
                and all(
                    z[j - y[0], i - x[0]] * vac[j - y[0], i - x[0]] < 0
                    for i, j in sites
                ),
                "packets",
            )
            seen.append(
                max(float(abs(abs(z[j - y[0], i - x[0]]) - A)) for i, j in sites)
            )
        if t < 128:
            z = generation(z)
    write(
        "fabric_launch",
        {"errors": errors, "packets": seen, "shell": shell(), "jets": jets},
    )
    np.save(OUT / "fabric_patch.npy", patch)


if __name__ == "__main__":
    run()
