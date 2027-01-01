"""Three-dimensional unary 20-coordinate control. All dynamics from audited CSR."""

from fractions import Fraction as F

import numpy as np

from ..kernel import law
from .audit import write
from .stock_filter import require

U = (8 - F(16, 11)) / 44
T = F(1, 2**20)
R = (U + T) / 2
VEL = (
    (1, 0, 0),
    (-1, 0, 0),
    (0, 1, 0),
    (0, -1, 0),
    (0, 0, 1),
    (0, 0, -1),
    (0, 0, 0),
    (0, 0, 0),
)
BAR = (1, 0, 3, 2, 5, 4, 6, 7)
N = 7
SHAPE = (N,) * 3
CENTER = (N // 2,) * 3
A = 0.04


def compile_cell():
    terms = []
    for dest in range(20):
        out = dest // 2
        diag = BAR[out] if out < 8 else 0
        offset = tuple(-v for v in VEL[diag]) if out < 8 else (0, 0, 0)
        for src in range(20):
            pair = src // 2
            polarity = (-1) ** (src % 2)
            if pair == 8:
                mult, sign = 8, polarity
            elif pair == 9:
                mult, sign = 4, 0 if out < 8 else polarity * (-1) ** (dest % 2)
            else:
                mult = 3 if pair == diag else 1
                sign = 0 if out >= 8 else polarity * (-1) ** (dest % 2 + (pair == diag))
            terms.append(law.StencilTerm(sign, mult, (offset,), dest, (src,)))
    cfg = law.ArcheConfig.relaxed(n_species=20)
    spec = law.HomogeneousLatticeSpec(
        shape=SHAPE, terms=tuple(terms), config=cfg, n_species=20, name="allways8"
    )
    csr = spec.compile()
    report = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    # Independent flat row enumeration using the coin matrix and reference loads.
    matrix = np.zeros((20, 20), int)
    pattern = np.ones((8, 8), int) - 4 * np.eye(8, dtype=int)
    matrix[:16, :16] = np.kron(pattern, [[1, -1], [-1, 1]])
    matrix[:, 16:18] = [8, -8]
    matrix[16:, 18:] = [[4, -4], [-4, 4]] * 2
    rows = []
    for site in np.ndindex(SHAPE):
        for i in range(20):
            row = i ^ 2 if i < 12 else i
            delta = VEL[i // 2] if i < 16 else (0, 0, 0)
            start = 20 * int(
                np.ravel_multi_index(tuple(np.add(site, delta)), SHAPE, mode="wrap")
            )
            target = []
            for j, v in enumerate(matrix[row]):
                weight = abs(int(v)) or (4 if j >= 18 else 3 if j < 2 else 1)
                target.append((int(np.sign(v)), weight, (start + j,)))
            rows.append(target)
    flat = law.compile_incoming_to_csr(len(rows), rows)
    basic = law.ConstraintAuditor.audit(flat, strict=True, u_schedule=[None, None])
    require(
        np.array_equal(flat.row_off, csr.row_off)
        and np.array_equal(flat.edges, csr.edges),
        "two encodings",
    )
    return law.FastCSRStepperF64(csr), {
        "lattice": report,
        "flat_rows": basic,
        "lattice_hash": csr.csr_sha256,
        "flat_hash": flat.csr_sha256,
    }


def walk(x):
    coin = x.sum(axis=-1, keepdims=True) / 4 - x
    out = np.empty_like(x)
    for j, v in enumerate(VEL):
        out[..., BAR[j]] = np.roll(coin[..., j], v, (0, 1, 2))
    return out


def impulse(x):
    # Discriminant <e,S e> in real space
    return (2 * x + sum(np.roll(x, v, (0, 1, 2)) for v in VEL[:6])) / 8


def run(step, seed, noise, steps):
    ref = np.array([float(R)] * 2)
    z = np.zeros((*SHAPE, 8))
    z[CENTER] = A * seed
    x = np.zeros((*SHAPE, 10, 2)) + float(U)
    x[..., :8, :] += z[..., None] * np.array([1, -1])
    x[..., 8:, :] += ref[:, None] * [1, -1]
    x += noise * np.random.default_rng(7919).uniform(-1, 1, x.shape)
    # The scalar recurrence is valid even for contrast launches with nonzero first read.
    p = z.sum(axis=-1) / np.sqrt(8)
    q = walk(z).sum(axis=-1) / np.sqrt(8)
    trace = []
    for tick in range(steps + 1):
        y = (x[..., 0] - x[..., 1]) / 2
        rail = y[..., :8]
        means = x.mean(axis=-1)
        read = rail.sum(axis=-1) / np.sqrt(8)
        trace.append(
            {
                "t": tick,
                "mean_error": float(abs(means - float(U)).max()),
                "ref_error": float(abs(y[..., 8:] - float(R)).max()),
                "wave_error": float(abs(z - rail).max()),
                "scalar_error": float(abs(p - read).max()),
                "low": float(x.min()),
                "high": float(x.max()),
                "stock": float((rail**2).sum()),
                "read": [
                    float(read[tuple(np.add(CENTER, v))] / A)
                    for v in ((0, 0, 0), *VEL[:6])
                ],
            }
        )
        if tick == steps:
            break
        x = step.step(x.ravel()).reshape(x.shape)
        z = walk(z)
        p, q = q, 2 * impulse(q) - p
    return trace


def main():
    require(F(16, 11) + 44 * U == 8 and 2 * R - T == U, "normalization")
    step, report = compile_cell()
    equal = np.ones(8) / np.sqrt(8)
    trials = dict(
        equal=equal,
        **{
            axis: (np.eye(8)[2 * i] - np.eye(8)[2 * i + 1]) / np.sqrt(2)
            for i, axis in enumerate("xyz")
        },
    )
    runs = {k: run(step, v, 0, 20) for k, v in trials.items()}
    runs["raw_blank"] = run(step, np.zeros(8), 1e-5, 128)
    runs["raw_equal"] = run(step, equal, 1e-5, 128)
    for name, rows in runs.items():
        print(name, rows[1]["read"], max(v["scalar_error"] for v in rows), rows[-1])
        require(min(v["low"] for v in rows) > 0, "rail positivity")
        if name in trials:
            require(
                max(
                    max(v["scalar_error"], v["wave_error"], abs(v["stock"] - A * A))
                    for v in rows
                )
                < 1e-12,
                "wave",
            )
            expected = np.zeros(7)
            if name == "equal":
                expected[0] = 0.25
                expected[1:] = 0.125
            else:
                j = 1 + 2 * "xyz".index(name)
                expected[j : j + 2] = [-0.25, 0.25]
            require(abs(rows[1]["read"] - expected).max() < 1e-12, "first impulse")
        else:
            require(
                max(rows[-1]["mean_error"], rows[-1]["ref_error"]) < 1e-12,
                "background recovery",
            )
            require(rows[-1]["wave_error"] > 1e-8, "surviving contrast")
    write(
        "allways_native",
        {
            "U": str(U),
            "R": str(R),
            "tau": str(T),
            "N": N,
            "amplitude": A,
            "noise_seed": 7919,
            "noise": 1e-5,
            "audit": report,
            "runs": runs,
            "scope": "Periodic 7³. No seam in first three ticks. CSR periodic comparison thereafter. Bounded raw noise on every coordinate at launch only.",
        },
    )


if __name__ == "__main__":
    main()
