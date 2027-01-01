"""Native blind half-line study. No incoming signal in the right exterior."""

import hashlib
import json
import secrets

import numpy as np

from .full_movie import OUT, materialize, require, rule, wave
from .gap_mode import fixed, transport

M = 208
LOCK = OUT.parent / "engine" / "two_port_order.json"


def launches():
    for seed, width, dist, total in [
        (462, 8, 0, 0.001),
        (793, 15, 4, 0.002),
        (536, 17, 0, 0.0015),
        (123, 9, 17, 0.012),
        (742, 6, 23, 0.032),
    ]:
        z = np.zeros((2, 2 * M))
        v = np.random.default_rng(seed).normal(size=(2, width))
        z[:, M - dist - width + 1 : M - dist + 1] = v * total / np.linalg.norm(v)
        yield str(seed), z
    z = np.zeros((2, 2 * M))
    yield "dark", z.copy()
    z[0, M] = 0.001
    yield "single", z.copy()
    z[1, M - 1] = 0.0005
    z[0, M - 9] = -0.0006
    yield "sparse", z


def replay(st, z, port=None):
    require(not z[:, :163].any() and not z[:, -163:].any(), "causal padding")
    _, r, _, s = fixed(0)
    one = np.ones(2 * M)
    v = materialize((r * one, s * one, 0 * one, z, np.zeros_like(z)))
    hist = []
    exterior = slice(M + 1, None)
    halo = hmax = hsource = err = 0.0
    for t in range(163):
        require(v[:, :22].min() > 0, "active")
        a = wave(v[:, :8])
        h = v[:, 22]
        if port is not None:
            port.append((h[M + 1], (v[M + 1, 0] - v[M + 1, 1]) / 2))
        hmax = max(hmax, float(abs(h[exterior]).max()))
        hsource = max(hsource, float(abs(h[: M + 1]).max()))
        halo = max(halo, float(abs(a[:, [0, -1]]).max()))
        require(halo < 1e-12 and not h[[0, -1]].any(), "halo")
        if t % 2 == 0:
            if hist:
                err = max(err, float(abs((a - transport(hist[-1]))[:, exterior]).max()))
            else:
                require(not a[:, exterior].any(), "initial exterior")
            hist.append(a)
        if t < 162:
            v = st.step(v.ravel()).reshape(v.shape)
    if hmax == 0:
        require(err < 1e-12, "free exterior")
    return np.array(hist), {
        "halo": halo,
        "hmax": hmax,
        "hsource": hsource,
        "error": err,
    }


def panel():
    cases = list(launches())
    if not LOCK.exists():
        with LOCK.open("x") as f:
            json.dump([secrets.token_hex(6) for _ in cases], f)
    ids = json.loads(LOCK.read_text())
    require(len(set(ids)) == len(cases) == len(ids), "opaque panel")
    _, st = rule(2 * M, "base")
    dark, _ = replay(st, np.zeros((2, 2 * M)))
    for key, (name, z) in sorted(zip(ids, cases)):
        a, checks = replay(st, z)
        require(np.array_equal(a[:, :, [0, -1]], dark[:, :, [0, -1]]), "dark boundary")
        yield key, name, a, checks


def inputs():
    rows = []
    for key, name, a, checks in panel():
        print(name, checks)
        p = (a[:, :, M + 1 : M + 3] ** 2).sum(1)
        rows.append({"id": key, "s1": p[:, 0].tolist(), "s2": p[:, 1].tolist()})
    raw = json.dumps({"rows": rows}, allow_nan=False).encode()
    path = OUT / "two_port_inputs.json"
    if path.exists():
        require(path.read_bytes() == raw, "changed inputs")
    else:
        path.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    inputs()
