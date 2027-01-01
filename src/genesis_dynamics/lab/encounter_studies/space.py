"""Replay the native six-channel 44176 extension and probe transmission on the fixed line."""

import json

import numpy as np

from ..kernel import ROOT, law
from ..runtime import require
from ..worlds import audit
from .audit import write
from .overtake import base_terms, rank
from .screen import OUT, m

N = 421
X = N // 2
Z = 1.0
for _ in range(64):
    Z = 4 * Z / (16 / 11 + 4 * Z) - 2**-20


def build(rule, feedback=True):
    terms = base_terms(rule)

    def add(s, g, k, *args):
        terms.append(
            law.StencilTerm(
                s, g, tuple((i,) for i, j in args), k, tuple(j for i, j in args)
            )
        )

    for i in (-1, 1):
        add(1, 2, 4, (i, 4))
        add(-1, 4, 5, (0, 2), (i, 4))
    add(0, 1, 4, (-1, 2), (0, 2), (1, 2))
    add(1, 7, 5, (0, 2))
    add(-1, 3, 5, (0, 2), (0, 4))
    add(0, 8, 5, (0, 4), (0, 4))
    if feedback:
        for k in range(4):
            for i in (-1, 0, 1):
                add(0, 1, k, (i, 5))
    spec = law.HomogeneousLatticeSpec(
        (N,),
        tuple(terms),
        n_species=6,
        config=law.ArcheConfig.relaxed(n_species=6),
        name="regenerative medium",
    )
    require(spec.is_reflection_symmetric(), "reflection")
    return audit(spec)


def tick(st, z):
    return st.step(z.ravel()).reshape(z.shape)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rule = json.loads((ROOT / "work/geodesic_mass/hunt227.json").read_text())[0]["rule"]
    folder = ROOT / "work/geodesic_space"
    proofs = json.loads((folder / "certificates.json").read_text())["proofs"]
    refs = json.loads((folder / "native.json").read_text())
    csr, st = build(rule)
    _, cut = build(rule, False)
    steps = {
        s: (seq[(i + 1) % len(seq)], dx[i], c)
        for c, (seq, dx, _) in enumerate(rule["cycles"])
        for i, s in enumerate(seq)
    }
    moving = [i for i, (_, dx, _) in enumerate(rule["cycles"]) if sum(dx)]

    def rev(s):
        return (s % 16) * 16 + s // 16

    def vec(a, b):
        return [int(steps[a][2] == k) + int(steps[b][2] == k) for k in moving]

    rows = []
    logs = []
    require(len(proofs) == len(refs) == 10 and rule["trial"] == 44176, "pin")
    for p, ref in zip(proofs, refs):
        l, r, g, a, b = p["input"]
        x, u, y, v = p["result"]
        for L, R, U, V in ((l, r, u, v), tuple(map(rev, (l, r, u, v)))):
            rows.append([j - k for j, k in zip(vec(L, R), vec(U, V))])
        z = np.zeros((N, 6))
        z[:, :4] = np.sign(m.seed(l, N, X)) * a + np.sign(m.seed(r, N, X + 2 + g)) * b
        z[:, 4] = Z
        mirror = z[::-1].copy()
        dark = z.copy()
        dark[:, 4] = 0
        off = z.copy()
        death = first = None
        low = Z
        peak = delta = 0
        for t in range(1, p["entry"] + 101):
            z = tick(st, z)
            mirror = tick(st, mirror)
            require(abs(mirror[::-1] - z).max() < 1e-8, "mirror")
            if death is None:
                dark = tick(st, dark)
                if not dark[:, :4].any():
                    death = t
            if t <= 12:
                off = tick(cut, off)
                delta = max(delta, abs(z[:, :4] - off[:, :4]).max())
                if delta > 1e-11 and first is None:
                    first = t
            low = min(low, z[:, 4].min())
            peak = max(peak, abs(z[:, 5]).max())
            if t >= p["entry"]:
                require(
                    np.array_equal(
                        np.sign(z[:, :4]),
                        np.sign(m.seed(u, N, X + x) + m.seed(v, N, X + y)),
                    ),
                    "tail",
                )
                require(not z[:, 5].any() and abs(z[:, 4] - Z).max() < 1e-8, "medium")
                u, dx, _ = steps[u]
                x += dx
                v, dy, _ = steps[v]
                y += dy
        logs.append(
            {"first": first, "death": death, "low": low, "peak": peak, "delta": delta}
        )
        require(
            death == ref["dark_death"]
            and first == ref["first"]
            and abs(delta - ref["feedback_delta12"]) < 1e-9,
            "reference",
        )
    odd = [vec(rule["cycles"][i][0][0], rev(rule["cycles"][i][0][0])) for i in moving]
    require(rank(rows) == 11 and rank(rows + odd) == 12, "rank")
    # Same bare fast probe in pre-existing medium gaps, including a paired feedback cut.
    probes = []
    cases = [(0.76, 3, w, 0) for w in (0, 1, 2, 4, 8, 16, 32, 64)]
    cases.extend((a, d, 16, 0) for a in (0.39, 0.40, 0.42, 0.76) for d in (2, 3))
    cases.extend((0.39, 2, 16, wait) for wait in (1, 2, 4, 8, 16, 32))
    cases.append((0.39, 2, 0, 0))
    for amp, d, width, wait in cases:
        for feedback, stepper in ((True, st), (False, cut)):
            z = np.zeros((N, 6))
            z[:, 4] = Z
            z[X + d : X + d + width, 4] = 0
            for _ in range(wait):
                z = tick(stepper, z)
            z[:, :4] = np.sign(m.seed(144, N, X)) * amp
            last = 0
            death = None
            for t in range(1, 101):
                z = tick(stepper, z)
                if not z[:, :4].any():
                    death = t
                    break
                if np.array_equal(np.sign(z[:, :4]), np.sign(m.seed(144, N, X + t))):
                    last = t
            probes.append([amp, d, width, wait, feedback, last, death])
    print(logs[0], [p for p in probes if p[0] == 0.39])
    require(all(p[-2:] == [100, None] for p in probes if not p[4]), "cut")
    write(
        "space",
        {
            "csr": csr.csr_sha256,
            "logs": logs,
            "probes": probes,
            "rank": rank(rows),
            "odd_rank": rank(rows + odd),
        },
    )


if __name__ == "__main__":
    main()
