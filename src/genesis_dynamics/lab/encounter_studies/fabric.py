"""Same-medium signal tests. Two CSR ticks per sign generation."""

import numpy as np

from ..kernel import law
from ..runtime import require
from ..worlds import audit
from .audit import write
from .screen import OUT


def step(z):
    def s(i):
        return (-1 if i % 8 >= 4 else 1) * (-1 if i in z else 1)

    def after(i):
        return s(i) if s(i - 2) != s(i + 2) else s(i - 2) * s(i - 1) * s(i + 1)

    return {
        i
        for i in {j + k for j in z for k in range(-2, 3)}
        if after(i) != (-1 if i % 8 >= 4 else 1)
    }


def trace(z, n=60):
    h = [z]
    for _ in range(n):
        h.append(step(h[-1]))
    return h


def weight(z):
    return sum((-1) ** (i % 2) for i in z if i - 2 not in z)


def flip(z):
    return {3 - i for i in z}


starts = [{-8, 11}, {-20, -8, 11}, {-8, 11, 23}]


def build(n):
    terms = [
        (4, (0, 0, 0)),
        (2, (-1, -1, 0)),
        (2, (0, 1, 1)),
        (8, (-2, -1, 1)),
        (8, (-1, 1, 2)),
        (-8, (-2, 0, 2)),
    ]
    edges = [
        law.StencilTerm(int(np.sign(k)), abs(k), tuple((x,) for x in loc), 0, (1, 1, 1))
        for k, loc in terms
    ]
    edges.append(law.StencilTerm(1, 8, ((0,),), 1, (0,)))
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(edges),
        n_species=2,
        config=law.ArcheConfig.relaxed(n_species=2),
        name="fabric",
    )
    require(spec.is_reflection_symmetric(), "reflection")
    return audit(spec)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 544
    csr, st = build(n)
    rng = np.random.default_rng(44176)
    x = 0.4434929834323935
    ab = np.array([x, 8 * x / (16 / 11 + 8 * x) - 2**-20])
    base = np.where(np.arange(-n // 2, n // 2) % 8 < 4, 1, -1)

    def field(z):
        a = base.copy()
        for j in z:
            a[j + n // 2] *= -1
        return a

    def check(h, noise, release=False):
        u = field(h[0])[:, None] * (ab + noise)
        ref = np.asarray(law.step_exact_fraction(csr, u.ravel()), float)
        require(abs(ref - st.step(u.ravel())).max() < 1e-14, "oracle")
        for i in range(1, 2 * len(h) - 1):
            if release and i == 257:
                u[[n // 2, n // 2 + 3]] *= -1
            u = st.step(u.ravel()).reshape(n, 2)

            def expected(t, i=i):
                return field(
                    h[t] ^ {0, 3} if release and t == 128 and i <= 256 else h[t]
                )

            require(
                np.array_equal(
                    np.sign(u), np.stack([expected((i + 1) // 2), expected(i // 2)], 1)
                ),
                "sign",
            )
            require((abs(abs(u) - ab) < [0.01, 0.005]).all(), "tube")

    records = []
    both = {-64, -62, 65, 67}
    for j, z in enumerate(starts):
        h = trace(z, 128)
        require(h[9] == h[-1] == [{0, 3}, {-4, 0, 3}, {0, 3, 7}][j], "write")
        released = h[:-1] + trace(h[-1] ^ {0, 3}, 24)
        for _ in range(6):
            check(released, rng.uniform(-1, 1, (n, 2)) * [0.00999, 0.00499], True)
        for p in (both, {-64, -62}, flip({-64, -62}), set()):
            h = trace(z | p)
            for _ in range(3):
                check(h, rng.uniform(-1, 1, (n, 2)) * [0.00999, 0.00499])
            ports = [[int(-6 in a), int(9 in a)] for a in h]
            if p == both:
                require(
                    ports[28] == [[1, 1], [0, 1], [1, 0]][j] and h[30] == h[-1], "read"
                )
                require(all(weight(a) == weight(h[0]) for a in h), "symmetric family")
            records.append(
                {
                    "start": sorted(z),
                    "probe": sorted(p),
                    "ports": ports,
                    "history": [sorted(a) for a in h],
                }
            )
    # All 8-site left inputs from -68 through -61. Compare with no record.
    rows = []
    for k in range(256):
        p = {i - 68 for i in range(8) if k >> i & 1}
        controls = trace(p)
        trials = [trace(p | z) for z in starts]
        diffs = [
            (a ^ b) - set(range(-8, 12)) for a, b in zip(trials[1][12:], trials[2][12:])
        ]
        reach = max((abs(2 * i - 3) for d in diffs for i in d), default=0)
        rows.append(
            {
                "k": k,
                "port_diff": any(
                    (-6 in a) != (-6 in b)
                    for a, b in zip(trials[1][12:], trials[2][12:])
                ),
                "reach": reach,
                "final": [sorted(q[-1]) for q in trials],
                "control": sorted(controls[-1]),
            }
        )
    witness = {0, 1, 2}
    require(
        step(witness) == {0, 1, 3, 4}
        and weight(witness) == 0
        and weight(step(witness)) == 1,
        "counterexample",
    )
    check(trace(witness), 0)
    print(
        sum(r["port_diff"] for r in rows),
        sum(bool(r["reach"]) for r in rows),
        max(r["reach"] for r in rows),
    )
    remote = []
    for d in range(0, 25, 4):
        probe = {-65 - d, -64 - d}
        probe |= flip(probe)
        t = 56 + d // 2
        readings = []
        for z in starts + [set()]:
            h = trace(z | probe, t)
            check(h, rng.uniform(-1, 1, (n, 2)) * [0.00999, 0.00499])
            require(h[12] == trace(z, 12)[12] ^ trace(probe, 12)[12], "premature")
            readings.append([int(s in h[-1]) for s in (-41, 44)])
        remote.append({"d": d, "t": t, "ports": readings})
    require(remote[0]["ports"] == [[0, 0], [1, 0], [0, 1], [0, 0]], "remote")
    write(
        "fabric",
        {"csr": csr.csr_sha256, "records": records, "screen": rows, "remote": remote},
    )


if __name__ == "__main__":
    main()
