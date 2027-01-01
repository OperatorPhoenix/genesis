"""Simultaneous axial walk and its exterior square at common momentum."""

from fractions import Fraction as F
from itertools import combinations

import numpy as np

from .allways import BAR, VEL, A, T, law, require, write

P = list(combinations(range(8), 2))
U = (8 - F(16, 11)) / 60
R = (U + T) / 3
SH = (5, 5, 5)
V = np.array(VEL)
I, J = np.array(P).T
C = np.ones((8, 8), int) - 4 * np.eye(8, dtype=int)


def build():
    rows = [[] for _ in range(39)]
    for i in range(8):
        rows[BAR[i]] = [(tuple(-V[i]), j, int(C[i, j])) for j in range(8)]
    for i, j in P:
        s, t = BAR[i], BAR[j]
        out = 8 + P.index(tuple(sorted((s, t))))
        for p, (a, b) in enumerate(P):
            v = int(C[i, a] * C[j, b] - C[i, b] * C[j, a])
            require(v % 4 == 0, "integer quarter minors")
            if v:
                rows[out].append(
                    (tuple(-V[i] - V[j]), 8 + p, v // 4 * (1 if s < t else -1))
                )
    terms = []
    for i, row in enumerate(rows):
        load = sum(abs(v) for _, _, v in row)
        require(load == (10 if i < 8 else 14 if i < 36 else 0), "row load")
        for rail in (0, 1):

            def add(d, j, w, sg, dest=2 * i + rail):
                for b in [0, 1]:
                    terms.append(
                        law.StencilTerm(
                            int(sg * (-1) ** b),
                            w,
                            (tuple(map(int, d)),),
                            dest,
                            (2 * j + b,),
                        )
                    )

            for d, j, v in row:
                add(d, j, abs(v), (-1) ** rail * (1 if v > 0 else -1))
            for j in (36, 37, 38):
                add(
                    (0, 0, 0),
                    j,
                    8 if j == 36 else 4,
                    1 if j < 38 else (-1) ** rail if i >= 36 else 0,
                )
            if i < 8:
                add((0, 0, 0), 8, 4, 0)
            if i >= 36:
                for j in [0, 1]:
                    add((0, 0, 0), j, 7, 0)
    spec = law.HomogeneousLatticeSpec(
        shape=SH,
        terms=tuple(terms),
        config=law.ArcheConfig.relaxed(n_species=78),
        n_species=78,
        name="wedge",
    )
    csr = spec.compile()
    report = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    return law.FastCSRStepperF64(csr), {
        "audit": report,
        "sha": csr.csr_sha256,
        "terms": len(terms),
    }


def wedge(a, b):
    return a[..., I] * b[..., J] - a[..., J] * b[..., I]


def trial(step, i):
    e = np.ones(8) / np.sqrt(8)
    b = (np.eye(8)[2 * i] - np.eye(8)[2 * i + 1]) / np.sqrt(2)
    seed = np.r_[b, wedge(e, b)]
    raw = np.full((*SH, 39, 2), float(U))
    raw[..., -3:, :] += float(R) * np.array([1, -1])
    raw[0, 0, 0, :36] += A * seed[:, None] * [1, -1]
    k = (
        2
        * np.pi
        * np.stack(np.meshgrid(*(np.fft.fftfreq(n) for n in SH), indexing="ij"), -1)
    )
    phase = np.exp(-1j * (k @ V.T))

    def advance(a):
        return ((a.sum(-1, keepdims=True) / 4 - a) * phase)[..., BAR]

    a = np.broadcast_to(e, phase.shape)
    f = np.broadcast_to(b, phase.shape)
    trace = []
    # Flat bands +1,-1 together with the moving pair generate all allowed frequencies.
    cos = (1 + np.cos(k).sum(-1)) / 4
    omega = np.arccos(np.clip(cos, -1, 1))
    for t in range(13):
        z = (raw[..., 0] - raw[..., 1]) / 2
        psi = np.fft.fftn(z[..., :36], axes=(0, 1, 2)) / A
        predicted = np.concatenate([f, wedge(a, f)], -1)
        err = float(abs(psi - predicted).max())
        require(err < 1e-11 and raw.min() > 0, "Fourier replay")
        proj = np.stack([psi[..., :8] @ b, psi[..., 8:] @ seed[8:]], -1)
        reads = proj[tuple(np.eye(3, dtype=int).T)]
        stocks = [float((z[..., s] ** 2).sum()) for s in (slice(8), slice(8, 36))]
        require(max(abs(s - A * A) for s in stocks) < 1e-12, "separate stock")
        trace.append(
            {
                "t": t,
                "err": err,
                "stock": stocks,
                "low": float(raw.min()),
                "axis_real": reads.real.tolist(),
                "axis_imag": reads.imag.tolist(),
                "mean": float(abs(raw.mean(-1) - float(U)).max()),
                "ref": float(abs(z[..., -3:] - float(R)).max()),
            }
        )
        if t < 12:
            raw = step.step(raw.ravel()).reshape(raw.shape)
            a, f = advance(a), advance(f)
    return trace, float(omega[1, 0, 0])


def main():
    step, data = build()
    runs = {}
    for i, name in enumerate("xyz"):
        runs[name], omega = trial(step, i)
        print(name, runs[name][1], max(r["err"] for r in runs[name]))
    write(
        "allways_wedge",
        dict(
            **data,
            U=str(U),
            R=str(R),
            tau=str(T),
            N=5,
            A=A,
            omega=omega,
            runs=runs,
            scope="5 cubed periodic. Both point inputs simultaneously, unit contrast and uniform wedge contrast times A. Axes order x,y,z. Columns walk and exterior square. Errors in normalized Fourier units.",
        ),
    )


if __name__ == "__main__":
    main()
