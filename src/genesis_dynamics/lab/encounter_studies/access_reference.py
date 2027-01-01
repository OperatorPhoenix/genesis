"""Reference clocks, vacuum and separate weak linear mode tests."""

from fractions import Fraction as F

import numpy as np

from .access import OUT, advance, build, m, require, write


def walk():
    rows = []
    for a in (0.6, 0.8, 0.96):
        b = np.sqrt(1 - a * a)
        rotation = np.array([[a, -b], [b, a]])
        for q in (0.0, 0.25, 0.8, 1.2):
            w = np.arccos(a * np.cos(q))
            U = np.diag(np.exp(1j * np.array([-q, q]))) @ rotation
            eig, V = np.linalg.eig(U)
            v = V[:, np.argmin(abs(eig - np.exp(-1j * w)))]
            velocity = float(abs((rotation @ v)[0]) ** 2 - abs((rotation @ v)[1]) ** 2)
            require(abs(velocity - a * np.sin(q) / np.sin(w)) < 1e-12, "current")
            for phase in (0.1, 1.0, 2.6):
                z = v * np.exp(1j * phase) * 1.7
                seq = []
                for _ in range(3):
                    seq.append(np.real(z * [1, np.exp(-1j * q)]))
                    z = U @ z
                p, x, y = seq
                c = (p + y) @ x / (2 * (x @ x))
                amp = (x @ x + y @ y - 2 * c * (x @ y)) / (1 - c * c)
                gap = 2 * np.linalg.det([x, y]) / amp
                require(abs(gap - b) < 1e-12, "gap")
                rows.append(
                    [
                        a,
                        q,
                        phase,
                        float(gap - b),
                        float(np.sqrt(1 - velocity**2)),
                        float((w - q * velocity) / np.arccos(a)),
                    ]
                )
    return rows


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 192
    x = n // 2
    csr, st = build(n)
    # Check every compiled term, including wraparound rows.
    shapes = set()
    for i in range(csr.n_coords):
        for edge in csr.edges[csr.row_off[i] : csr.row_off[i + 1]]:
            loc = tuple(
                sorted(
                    {
                        (int(j) // 4 - i // 4 + x) % n - x
                        for j in list(edge)[:3]
                        if j >= 0
                    }
                )
            )
            require(
                loc in ((0,), (-1,), (1,), (-2, -1), (-1, 0), (0, 1), (1, 2)), "support"
            )
            shapes.add(loc)
    print(sorted(shapes))
    periods = []
    for k, dt, dx in ((0, 3, 0), (24, 5, 1)):
        a = m.seed(k, n, x)
        for _ in range(1800):
            a = advance(st, a)
        initial = a.copy()
        angles = []
        for t in range(dt + 1):
            core = np.flatnonzero((a * a).sum(1) > 1)
            require(len(core) == 2 and np.diff(core)[0] == 1, "core")
            angles.append(np.angle(complex(*a[core[0], :2])))
            if t < dt:
                a = advance(st, a)
        turns = float(np.diff(np.unwrap(angles)).sum() / (2 * np.pi))
        error = float(abs(a - np.roll(initial, dx, axis=0)).max())
        require(abs(turns + 1) < 1e-11 and error < 1e-12, "return")
        periods.append([k, dt, dx, turns, error])
    pulse = []
    for amp in (0.0001, 0.03, 0.8, 1.0):
        a = np.zeros((n, 4))
        a[x, 3] = amp
        b = -a
        first = {}
        for t in range(80):
            if not a.any():
                break
            require(np.array_equal(a, -b), "vacuum signs")
            for j in np.flatnonzero(a[x:, 3]):
                first.setdefault(int(j), t)
            a, b = advance(st, a), advance(st, b)
        require(not a.any() and not b.any(), "decay")
        pulse.append([amp, first, t])
    bound = F(1)
    for _ in range(32):
        bound = max(F(0), bound / (F(16, 11) + bound) - F(1, 2**20))
    require(bound == 0 and pulse[2][1][7] == 28 and pulse[2][2] == 48, "pulse")
    pair = []
    for k in (16, 24):
        a = m.seed(k, n, x)
        for _ in range(4):
            a = advance(st, a)
        pair.append(float(a[x + 2, 3]))
    require(pair[0] > 0.35 and pair[1] < -0.75, "near")
    modes = walk()
    print(periods, pulse, pair, max(abs(r[3]) for r in modes), modes[6])
    write(
        "access_reference",
        {
            "csr": csr.csr_sha256,
            "periods": periods,
            "shapes": sorted(shapes),
            "pulse": pulse,
            "pair": pair,
            "modes": modes,
        },
    )


if __name__ == "__main__":
    run()
