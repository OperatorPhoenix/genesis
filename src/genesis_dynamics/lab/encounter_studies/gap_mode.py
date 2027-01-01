"""Native negative-turn replay on cyclic and vacuum-padded domains."""

import hashlib

import numpy as np

from .plane import ROOT
from .timing import fixed
from .two_bank import (
    C,
    T,
    compile_rows,
    encode,
    native_rows,
    pack,
    require,
    transport,
    wave,
    write,
)

path = ROOT / "work/geodesic_correspondence/gapmode/new128.npy"


def signed_rows(n, cut):
    rows = native_rows(n, emit=cut != "emit", angle=cut != "turn")
    if cut != "positive":
        for j in range(n):
            for i in range(4, 8):
                row = rows[j * 23 + i]
                for k, (sign, m, ids) in enumerate(row):
                    if len(ids) == 2:
                        row[k] = (-sign, m, ids)
    return rows


def rule(n, cut):
    return compile_rows(signed_rows(n, cut))


def expected(z, t):
    r, h, x, y = z[t % 8].T
    sign = (-1) ** (t // 8)
    a = encode(1.2 * r - float(T), r, sign * r * x, sign * r * y)
    u, _, x, y = z[(t - 1) % 8].T
    l, d = np.roll(u, 1), np.roll(u, -1)
    s = 40 * l * d / (float(C) + 152 * (1.2 * l - float(T)) * (1.2 * d - float(T)))
    p, q = transport(np.stack([x, y])) * ((-1) ** ((t - 1) // 8))
    return pack(a, encode(1.2 * s - float(T), s, s * p, s * q), h)


def trial(st, z, kind, steps):
    n = z.shape[1]
    mid = n // 2
    refs = [expected(z, t) for t in range(16)]
    state = refs[0].copy()
    if kind.startswith("noise"):
        eps = float(kind[5:])
        state[:, :22] += np.random.default_rng(283).uniform(-eps, eps, (n, 22))
    if kind.startswith("scale"):
        scale = float(kind[5:])
        base = state[:, 0:2].mean(1)
        state[:, 4:8] = base[:, None] + scale * (state[:, 4:8] - base[:, None])
    if kind.startswith("phase"):
        flips = np.random.default_rng(int(kind[5:])).integers(2, size=n).astype(bool)
        state[flips, 4:8] = state[flips, 4:8][:, [1, 0, 3, 2]]
        require(
            np.array_equal(
                (wave(state[:, :8]) ** 2).sum(0), (wave(refs[0][:, :8]) ** 2).sum(0)
            ),
            "matched power",
        )
    if kind == "field":
        state[:, 22] = 0
    if kind == "local":
        state[mid, 4] += 0.001
    if kind == "cold":
        u, r, v, s = fixed(0)
        state[:, 22] = 0
        ones = np.ones(n)
        x, y = wave(state[:, :8])
        state = pack(
            encode(ones * u, ones * r, r * x, r * y),
            encode(ones * v, ones * s, 0 * ones, 0 * ones),
            0 * ones,
        )
    pos = np.arange(n) - mid
    log = []
    minrail = 1.0
    first = None
    maxerr = 0.0
    least = 1.0
    norms = []
    for t in range(steps + 1):
        minrail = min(minrail, float(state[:, :22].min()))
        if minrail <= 0:
            break
        power = sum((wave(state[:, k : k + 8]) ** 2).sum(0) for k in (0, 8))
        total = power.sum()
        norms.append(float(total))
        fraction = power[abs(pos) <= 8].sum() / total
        least = min(least, float(fraction))
        err = float(abs(state - refs[t % 16]).max())
        maxerr = max(maxerr, err)
        if first is None and err > 1e-4:
            first = t
        if t in (
            0,
            1,
            2,
            4,
            8,
            16,
            32,
            48,
            64,
            96,
            128,
            192,
            208,
            256,
            512,
            1024,
            2048,
            4096,
            steps,
        ):
            log.append(
                [
                    t,
                    err,
                    float(total),
                    float(fraction),
                    float(power @ pos / total),
                    float(power.max() / total),
                    float(state[:, 22].max()),
                    float(power[[0, -1]].sum()),
                ]
            )
        if t < steps:
            state = st.step(state.ravel()).reshape(state.shape)
    print(n, kind, t, first, maxerr, least, minrail, log[-1], flush=True)
    return {
        "kind": kind,
        "n": n,
        "t": t,
        "first": first,
        "maxerr": maxerr,
        "least": least,
        "minrail": minrail,
        "norm": [min(norms), max(norms)],
        "log": log,
    }


def source():
    require(
        hashlib.sha256(path.read_bytes()).hexdigest()
        == "92e892b5333d811351e89f79997b233f85b80e9e5e70ab5250444c833f24114d",
        "changed input",
    )
    return np.load(path, allow_pickle=False)


def phase_controls():
    n = 512
    csr, st = rule(n, "base")
    z = np.zeros((8, n, 4))
    z[:, :, 0] = fixed(0)[1]
    z[:, 192:320] = source()
    rows = [trial(st, z, "phase" + str(seed), 208) for seed in range(4)]
    write("gap_phase", {"csr": csr.csr_sha256, "logs": rows})


def run():
    src = source()
    logs = []
    rules = {}
    for n, cut, kinds, steps in [
        (
            128,
            "base",
            ["base", "noise1e-9", "noise1e-5", "local", "scale0.99", "scale1.01"],
            4096,
        ),
        (256, "base", ["base", "noise1e-5", "scale0.8", "cold", "field"], 1024),
        (
            512,
            "base",
            [
                "base",
                "noise1e-5",
                "scale0.99",
                "scale0.8",
                "scale0.4",
                "scale0.1",
                "cold",
            ],
            208,
        ),
        (512, "emit", ["emit"], 208),
        (512, "turn", ["turn"], 208),
        (512, "positive", ["positive"], 208),
    ]:
        csr, st = rule(n, cut)
        rules[f"{n}/{cut}"] = csr.csr_sha256
        z = np.zeros((8, n, 4))
        z[:, :, 0] = fixed(0)[1]
        z[:, n // 2 - 64 : n // 2 + 64] = src
        for kind in kinds:
            logs.append(trial(st, z, kind, steps))
    require(all(row["minrail"] > 0 for row in logs), "active")
    write(
        "gap_corrected",
        {
            "source": hashlib.sha256(path.read_bytes()).hexdigest(),
            "rules": rules,
            "logs": logs,
        },
    )
    phase_controls()


if __name__ == "__main__":
    run()
