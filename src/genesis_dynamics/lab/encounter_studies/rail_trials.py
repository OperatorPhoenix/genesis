"""Fixed controls, paired-state gain and unfiltered basins for Carry."""

import numpy as np

from .rail import (
    OUT,
    PROPOSED,
    C,
    F,
    R,
    U,
    build,
    lawstep,
    pack,
    require,
    vectors,
    write,
)

A, B = float(U), float(R)


def launch(n):
    z = np.full(n, A)
    x = np.zeros(n)
    y = np.zeros(n)
    x[0] = 0.06
    y[2] = 0.05
    return np.array(pack(z, np.full(n, B), x, y)).reshape(n, 12)


def energy(z):
    return float((vectors(z)[:, 1:] ** 2).sum())


def split(z):
    v = vectors(z)
    u = z.reshape(len(z), 6, 2).mean(2)
    return float(max(abs(u - A).max(), abs(v[:, 0] - B).max()))


def shifted(z):
    _, x, y = vectors(z).T
    return np.roll(x, 1) ** 2 + np.roll(y, -1) ** 2


def background(z):
    r = vectors(z)[:, 0]
    u = z[:, :2].mean(1)
    return float(C) + 18 * u + 4 * r + 8 * (np.roll(u, 1) + np.roll(u, -1))


def trial(st, z, ticks):
    e0 = energy(z)
    logs = []
    residual = 0.0
    minimum = 1.0
    first = None
    for t in range(ticks + 1):
        if t in (0, 1, 2, 8, 32, 128, 512, ticks):
            logs.append([t, energy(z), split(z), float(z.min())])
        if t == ticks:
            break
        v = st.step(z.ravel()).reshape(z.shape)
        minimum = min(minimum, float(v.min()))
        if min(v.min(), z.min()) <= 0 and first is None:
            first = t
        if first is None and t >= 1:
            d = background(z)
            residual = max(
                residual,
                float(
                    abs(
                        (vectors(v)[:, 1:] ** 2).sum(1) - shifted(z) * (10 / d) ** 2
                    ).max()
                ),
            )
        z = v
    require(residual < 1e-12, "gain")
    return {
        "logs": logs,
        "output_ratio": energy(z) / e0,
        "nonpositive": first,
        "minimum": minimum,
        "residual": residual,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 32
    csr, st = build(n)
    base = launch(n)
    samples = {}
    for name in (
        "control",
        "old",
        "uniform",
        "localized",
        "alternating",
        "reference",
        "pulse",
        "signal",
        "overload",
    ):
        z = base.copy()
        if name == "old":
            z += float(PROPOSED) - A
            z[:, :4] += (float(PROPOSED) - A) / 2 * np.array([1, -1, 1, -1])
        if name == "uniform":
            z += 0.02
        if name == "localized":
            z[1] += 0.02
        if name == "alternating":
            z[::2] += 0.02
            z[1::2] -= 0.02
        if name == "reference":
            z[1, :4] += 0.02 * np.array([1, -1, 1, -1])
        if name == "pulse":
            z[1, 0] += 0.02
        if name == "signal":
            z[0, 4:8] += 0.01 * np.array([1, -1, 1, -1])
        if name == "overload":
            z[0, 4:8] += 0.32 * np.array([1, -1, 1, -1])
        r = trial(st, z, 4096 if name == "control" else 768)
        samples[name] = r
        print(name, r["output_ratio"], r["nonpositive"], r["logs"][-1][2], flush=True)
    require(abs(samples["control"]["output_ratio"] - 1) < 1e-11, "drift")
    # An invisible one-site displacement in the reference input.
    q = pack([U] * n, [R] * n, [F(1, 20)] * n, [F(0)] * n)
    v = q.copy()
    v[0] += F(1, 100)
    v[1] -= F(3, 100)
    require(lawstep(csr, q) == lawstep(csr, v), "null input")
    panels = {}
    for name, eps in (
        ("small", 0.001),
        ("medium", 0.03),
        ("large", 0.1),
        ("positive", 0.0),
        ("signed", 0.0),
    ):
        rng = np.random.default_rng(443)
        cases = []
        for _ in range(32):
            raw = rng.uniform(-1, 1, base.shape)
            z = base + eps * raw if eps else (abs(raw) if name == "positive" else raw)
            v = st.step(z.ravel()).reshape(z.shape)
            result = trial(st, v, 512)
            cases.append(
                [
                    result["nonpositive"],
                    result["logs"][-1][2],
                    energy(v),
                    result["logs"][-1][1],
                    result["residual"],
                ]
            )
        panels[name] = cases
        print(
            name,
            sum(r[1] < 1e-8 for r in cases),
            sum(r[0] is None for r in cases),
            flush=True,
        )
    write(
        "rail_trials",
        {
            "csr": csr.csr_sha256,
            "samples": samples,
            "panels": panels,
            "null_exact": True,
        },
    )


if __name__ == "__main__":
    run()
