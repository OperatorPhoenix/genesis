"""Matched three-stage axial responses. The native graph updates all banks every tick."""

import numpy as np

from .allways import BAR, CENTER, SHAPE, VEL, A, N, R, T, U, law, require, walk, write

ZERO = (0, 0, 0)


def generator(axis):
    v = np.cross(np.eye(3, dtype=int)[axis], np.eye(3, dtype=int)).T
    return np.block([[np.zeros_like(v), v.T], [v, np.zeros_like(v)]])


def taps(width, stage):
    if width == 8:
        if stage == 2:
            yield ZERO, 4 * np.eye(8, dtype=int)
        else:
            for i, v in enumerate(VEL):
                w = np.zeros((8, 8), int)
                w[BAR[i]] = 1
                w[BAR[i], i] = -3
                yield v, w
    else:
        h = generator(stage)
        yield ZERO, 4 * (np.eye(6, dtype=int) - h @ h)
        for s in [-1, 1]:
            yield tuple(s * x for x in VEL[2 * stage]), 2 * (h @ h + s * h)


def build(width):
    count = 3 * width
    n = 2 * (count + 2)
    terms = []
    rows = [[] for _ in range(count + 2)]
    for stage in range(3):
        for vel, w in taps(width, stage):
            for i, j in zip(*np.nonzero(w)):
                rows[((stage + 1) % 3) * width + i].append(
                    (tuple(-t for t in vel), int(stage * width + j), int(w[i, j]))
                )
    for pair, row in enumerate(rows):
        for a in range(2):
            dest = 2 * pair + a

            def add(d, src, m, sign, dest=dest):
                for b in range(2):
                    terms.append(
                        law.StencilTerm(sign * (-1) ** b, m, (d,), dest, (2 * src + b,))
                    )

            add(ZERO, count, 8, 1)
            add(ZERO, count + 1, 4, (-1) ** a if pair >= count else 0)
            load = 10
            for d, src, w in row:
                add(d, src, abs(w), (-1) ** a * (1 if w > 0 else -1))
                load -= abs(w)
            for src in range(count):
                if not load:
                    break
                if all(src != j for _, j, _ in row):
                    m = min(8, load)
                    add(ZERO, src, m, 0)
                    load -= m
            require(load == 0, "row denominator")
    spec = law.HomogeneousLatticeSpec(
        shape=SHAPE,
        terms=tuple(terms),
        config=law.ArcheConfig.relaxed(n_species=n),
        n_species=n,
        name=f"bank{width}",
    )
    csr = spec.compile()
    audit = law.ConstraintAuditor.audit(
        csr, spec=spec, strict=True, u_schedule=[None, None]
    )
    return law.FastCSRStepperF64(csr), {
        "n": n,
        "terms": len(terms),
        "audit": audit,
        "sha": csr.csr_sha256,
    }


def ideal(z):
    y = np.empty_like(z)
    if z.shape[-1] == 8:
        y[..., 0, :] = z[..., 2, :]
        for i in [0, 1]:
            y[..., i + 1, :] = walk(z[..., i, :])
    else:
        for i in range(3):
            # Independent characteristic variables E and B, propagated oppositely.
            e, b = np.split(z[..., i, :], 2, axis=-1)
            unit = np.eye(3)[i]
            p = np.roll(e - np.cross(unit, b), 1, axis=i)
            m = np.roll(e + np.cross(unit, b), -1, axis=i)
            f = (p + m) / 2
            g = np.cross(unit, (p - m) / 2)
            f[..., i] = e[..., i]
            g[..., i] = b[..., i]
            y[..., (i + 1) % 3, :] = np.concatenate([f, g], axis=-1)
    return y


def trial(step, w, seed, noise=0):
    z = np.zeros((*SHAPE, 3, w))
    z[CENTER + (0,)] = A * seed
    x = np.full((*SHAPE, 3 * w + 2, 2), float(U))
    x[..., :-2, :] += z.reshape(*SHAPE, -1, 1) * [1, -1]
    x[..., -2:, :] += float(R) * np.array([1, -1])
    x += noise * np.random.default_rng(7919).uniform(-1, 1, x.shape)
    frames = []
    for t in range(49 if noise else 13):
        d = (x[..., 0] - x[..., 1]) / 2
        rail = d[..., :-2].reshape(z.shape)
        rec = {
            "t": t,
            "stock": (rail**2).sum((0, 1, 2, 4)).tolist(),
            "err": float(abs(rail - z).max()),
            "low": float(x.min()),
            "mean": float(abs(x.mean(-1) - float(U)).max()),
            "ref": float(abs(d[..., -2:] - float(R)).max()),
        }
        if t % 3 == 0:
            s = rail[..., 0, :] @ seed / A
            spec = np.fft.fftn(np.fft.ifftshift(s))
            rec["return"] = float(s[CENTER])
            rec["axes"] = [
                [float(q.real), float(q.imag)]
                for q in (spec[tuple(idx)] for idx in np.eye(3, dtype=int))
            ]
        frames.append(rec)
        require(rec["low"] > 0, "positive")
        if not noise:
            require(
                max(rec["err"], abs(sum(rec["stock"]) - A * A), rec["mean"], rec["ref"])
                < 1e-12,
                "native response",
            )
        x = step.step(x.ravel()).reshape(x.shape)
        z = ideal(z)
    return frames


def main():
    result = {}
    for w, label in [(8, "acoustic"), (6, "curl")]:
        step, data = build(w)
        runs = {}
        k = 2 * np.pi / N
        for i, name in enumerate("xyz"):
            seed = (
                (np.eye(w)[2 * i] - np.eye(w)[2 * i + 1]) / np.sqrt(2)
                if w == 8
                else np.eye(w)[i]
            )
            runs[name] = trial(step, w, seed)
            pred = np.ones(3) if w == 8 else np.full(3, np.cos(k))
            pred[i] = 1 - 0.5 * np.sin(k) ** 2 if w == 8 else 1
            require(
                abs(np.array(runs[name][3]["axes"])[:, 0] - pred).max() < 1e-12,
                "first strobe",
            )
        if w == 8:
            runs["equal"] = trial(step, w, np.ones(8) / np.sqrt(8))
        runs["raw"] = trial(step, w, seed, 1e-5)
        require(runs["raw"][-1]["mean"] < 1e-9, "noise recovery")
        result[label] = dict(**data, runs=runs)
        print(label, data["n"], data["terms"], runs["x"][3], runs["raw"][-1]["mean"])
    write(
        "allways_banks",
        {
            "results": result,
            "N": N,
            "A": A,
            "U": str(U),
            "R": str(R),
            "tau": str(T),
            "noise": 1e-5,
            "seed": 7919,
            "scope": "Periodic. Three simultaneous banks. Unpadded. Axes are Fourier self overlaps on the first nonzero axial modes. Raw errors compare with unperturbed control.",
        },
    )


if __name__ == "__main__":
    main()
