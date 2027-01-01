"""Uniform carrier-free rail reduction with native outer-speed comparisons."""

from hashlib import sha256

import numpy as np

from .audit import OUT
from .wavework import SH, Reciprocal, put, require, write


class Scalar:
    """A pair is (mean minus U, contrast). Both carrier axes share a mean."""

    def __init__(self, number=float):
        self.u = number(6) / 55
        self.tau = number(1) / 2**20
        self.base = self.u + self.tau
        self.A = self.u / 2

    def pair(self, x, d):
        # Before threshold the two values are (base +/- x)/(1+d).
        if abs(x) <= self.base - self.tau * (1 + d):
            return -self.base * d / (1 + d), x / (1 + d)

        def shrink(y):
            return max(0, y / (1 + d) - self.tau) - max(0, -y / (1 + d) - self.tau)

        a, b = shrink(self.base + x), shrink(self.base - x)
        return (a + b) / 2 - self.u, (a - b) / 2

    def load(self, p):
        return max(p[0], -2 * self.u - p[0], abs(p[1]) - self.u)

    def copy(self, p):
        return self.pair(p[1], self.load(p))

    def product(self, a, b):
        return self.u * (a + b) + a * b

    def step(self, state):
        f1, g1, z1, l1 = map(self.copy, state)
        f2, g2, z2, l2 = map(self.copy, (f1, g1, z1, l1))
        bz = self.pair(0, self.load(z1) / 2)
        f3, g3, z3, l3, b3 = map(self.copy, (f2, g2, z2, l2, bz))
        num = self.pair(2 * f2[1], 2 * self.load(f2) + 2 * self.product(z2[0], bz[0]))
        f4, z4, l4, b4 = map(self.copy, (f3, z3, l3, b3))
        aux = self.pair(f3[1] + g3[1] / 2, self.load(f3) + self.load(g3) / 2)
        den = self.load(num) + (6 * self.u + 2) * self.product(z3[0], z3[0])
        turn = self.pair(num[1], den)
        out = self.pair(2 * (turn[1] - aux[1]), 2 * (self.load(turn) + self.load(aux)))
        znew = self.pair(
            0,
            2 * self.load(b4)
            + self.load(l4)
            + 2 * self.product(z4[0], self.load(turn)),
        )
        return (out, self.copy(f4), znew, self.copy(z4)), (num, turn, aux)


def trial(g, step, m, phase):
    model = Scalar()
    v = model.A / (m - phase)
    init = np.zeros((*SH, 6))
    init[..., 5] = -v
    raw = g.blank()
    put(raw, g.banks[0], init)
    state = ((0.0, 0.0), (0.0, -v), (0.0, 0.0), (0.0, 0.0))
    frames = []
    peak = 0.0
    first = None
    snapshots = []
    for n in range(m + 21):
        row = raw[0, 0, 0]
        bank = g.banks[0]
        rec = row[bank : bank + 12].reshape(6, 2)
        values = np.stack([rec.mean(1) - model.u, (rec[:, 0] - rec[:, 1]) / 2], axis=1)
        f, g0, z, l = state
        peak = max(peak, abs(values - [z, z, f, l, l, g0]).max())
        if n >= m - 2:
            frames.append(
                {
                    "n": n,
                    "observed": values.tolist(),
                    "reduced": state,
                    "ratio": (values[2, 1] - values[5, 1]) / v,
                    "reduced_ratio": (f[1] - g0[1]) / v,
                }
            )
        if n == m + 20:
            snapshots.append(row.copy())
            break
        state, special = model.step(state)
        for i in range(5):
            if n >= m - 2:
                snapshots.append(raw[0, 0, 0].copy())
            raw = step.step(raw.ravel()).reshape(raw.shape)
            if first is None and raw.min() <= 0:
                first = 5 * n + i + 1
            if i in (2, 3):
                j = g.banks[i + 1] + 16
                pair = raw[0, 0, 0, j : j + (2 if i == 2 else 4)].reshape(-1, 2)
                actual = np.stack(
                    [pair.mean(1) - model.u, (pair[:, 0] - pair[:, 1]) / 2], axis=1
                )
                peak = max(
                    peak, abs(actual - (special[:1] if i == 2 else special[1:])).max()
                )
    print(m, phase, v, first, frames[-1]["ratio"], peak, flush=True)
    return {
        "m": m,
        "phase": phase,
        "v": v,
        "first_nonpositive": first,
        "peak": peak,
        "frames": frames,
    }, np.stack(snapshots)


def main():
    g = Reciprocal()
    step, graph = g.compile()
    rows = []
    raw = []
    for m in (6, 54, 545):
        for phase in (0.0, 0.3, 0.5, 0.75):
            row, record = trial(g, step, m, phase)
            rows.append(row)
            raw.append(record)
    path = OUT / "rail_flight.npz"
    np.savez_compressed(path, raw=np.stack(raw))
    write(
        "rail_flight",
        {
            "graph": graph,
            "scope": "Continuous native 5-cubes from F=0 and G=-v. Each origin raw record starts at tick 5(m-2), ends at 5(m+20). Peak covers section pairs and N,T,aux. Reduced state order F,G,carrier,carrier lag in mean deviations and contrasts.",
            "raw_sha": sha256(path.read_bytes()).hexdigest(),
            "rows": rows,
        },
    )
    require(max(x["peak"] for x in rows) < 1e-8, "outer comparison")


if __name__ == "__main__":
    main()
