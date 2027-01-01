"""Local sign convention, arbitrary states and mixed orientation returns."""

from itertools import product

import numpy as np

from .rail import OUT, F, build, lawstep, require, vectors, write
from .rail_trials import energy, launch, split


def flip(z, sign):
    q = z.copy()
    mask = sign < 0
    q[mask, :4] = -z[mask, :4]
    q[mask, 4:] = -z[mask, 4:].reshape(-1, 4, 2)[:, :, ::-1].reshape(-1, 8)
    return q


def generators(n):
    from .rail import incoming

    rows = incoming(n)
    for j in range(n):

        def g(k, j=j):
            if k // 12 != j:
                return 1, k
            return -1, k if k % 12 < 4 else k ^ 1

        for i, row in enumerate(rows):
            sign, index = g(i)
            left = sorted((s * g(k)[0], m, g(k)[1]) for s, m, (k,) in row)
            right = sorted((s * sign, m, k) for s, m, (k,) in rows[index])
            require(left == right, "signed incidence")
    return n


def rational():
    csr, _ = build(3)
    rng = np.random.default_rng(392)

    def step(q):
        return np.asarray(lawstep(csr, q.ravel().tolist()), object).reshape(q.shape)

    for _ in range(8):
        q = np.array(
            [F(int(i), 111) for i in rng.integers(-111, 112, 36)], object
        ).reshape(3, 12)
        for s in product((-1, 1), repeat=3):
            signs = np.array(s)
            require(
                np.array_equal(step(flip(q, signs)), flip(step(q), signs)),
                "orientation",
            )
    from .rail import R, U, pack

    q = pack([U] * 3, [R, R + F(1, 50), R], [F(3, 50), 0, 0], [0, 0, F(1, 20)])

    def norm(v):
        return sum(
            sum((v[j + i] - v[j + i + 1]) ** 2 for i in (4, 8)) / (v[j] - v[j + 1]) ** 2
            for j in range(0, len(v), 12)
        )

    ratio = norm(lawstep(csr, q)) / norm(q)
    require(
        ratio == (R / (R + F(1, 50))) ** 2 and ratio < 1, "normalized counterexample"
    )
    return str(ratio)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    checks = rational()
    n = 32
    csr, st = build(n)

    def step(q):
        return st.step(q.ravel()).reshape(q.shape)

    def normalized(q):
        r, x, y = vectors(q).T
        return float(np.sum((x * x + y * y) / r**2))

    controls = []
    for name in ("uniform", "local", "reference", "mixed"):
        q = launch(n)
        if name == "uniform":
            q += 0.02
        if name == "local":
            q[1] += 0.02
        if name == "reference":
            q[1, :4] += 0.02 * np.array([1, -1, 1, -1])
        if name == "mixed":
            q = flip(q, np.random.default_rng(612).choice([-1, 1], n))
        initial = normalized(q)
        for t in range(769):
            if t in (0, 1, 16, 768):
                controls.append([name, t, normalized(q) / initial, energy(q)])
            if t < 768:
                q = step(q)
    print(controls, flush=True)
    panels = {}
    for kind in ("positive", "signed"):
        rng = np.random.default_rng(443)
        logs = []
        for _ in range(32):
            q = rng.uniform(-1, 1, (n, 12))
            if kind == "positive":
                q = abs(q)
            record = []
            last_bad = 0
            last_change = 0
            old = None
            for t in range(1, 2049):
                q = step(q)
                signs = np.sign(q[:, 0] + q[:, 1])
                if old is not None and np.any(old != signs):
                    last_change = t
                old = signs
                if np.any(q * signs[:, None] <= 0):
                    last_bad = t
                if t in (1, 128, 512, 1024, 2048):
                    record.append(
                        [t, int((signs < 0).sum()), split(flip(q, signs)), energy(q)]
                    )
            logs.append(
                {"last_bad": last_bad, "last_change": last_change, "record": record}
            )
        panels[kind] = logs
        print(
            kind,
            [
                (
                    t,
                    sum(r["record"][i][2] < 1e-8 for r in logs),
                    sum(r["last_bad"] < t for r in logs),
                )
                for i, t in enumerate((1, 128, 512, 1024, 2048))
            ],
            flush=True,
        )
    write(
        "rail_gauge",
        {
            "csr": csr.csr_sha256,
            "exact": 64,
            "generators": [generators(k) for k in (3, 5, 8, 32)],
            "normalized_ratio": checks,
            "controls": controls,
            "panels": panels,
        },
    )


if __name__ == "__main__":
    run()
