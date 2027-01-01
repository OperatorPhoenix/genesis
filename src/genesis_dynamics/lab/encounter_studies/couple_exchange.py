"""96-site periodic clock exchanges. No padding or off-ring conclusions."""

import hashlib
import json

import numpy as np

from .gap_mode import expected, require, rule, wave, write
from .gap_recoil import c, materialize, tau
from .plane import ROOT

D = ROOT / "work/geodesic_correspondence/couples"
J = np.arange(96) - 48
E = 1e-6


def centers(z):
    p = (z[:2] ** 2).sum(0)
    left = (J < 0) + 0.5 * (J == 0)
    return np.array([(f * p) @ J / (f @ p) for f in (left, 1 - left)])


def replay(st, seed, g, v, e):
    r, h, x, y = seed[0].T
    old = seed[-1, :, 0]
    w = np.stack([x, y])
    z = w + e * v[:2]
    for k in range(2):
        z[:, k::2] *= np.linalg.norm(w[:, k::2]) / np.linalg.norm(z[:, k::2])
    r, h, old = (r, h, old) + e * v[2:]
    require(h.min() >= 0, "field")
    l, d = np.roll(old, 1), np.roll(old, -1)
    s = 40 * l * d / (c + 152 * (1.2 * l - tau) * (1.2 * d - tau))
    state = materialize((r, s, h, z, np.zeros_like(z)))
    records = {}
    error = 0.0
    refs = [expected(seed, t) for t in range(16)]
    for t in range(257):
        if not e:
            error = max(error, float(abs(state - refs[t % 16]).max()))
        require(state[:, :22].min() > 0, "rails")
        a = state[:, :8]
        r = (a[:, 0] - a[:, 1]) / 2
        if t in (0, 4, 8, 256):
            x, y = wave(a)
            out = np.stack([x, y, r, state[:, 22], old])
            if t == 4:
                out = out[:, (-np.arange(96)) % 96]
                out[:2] = g * out[[1, 0]] * np.array([[1], [-1]])
            elif t == 8:
                out[:2] *= -1
            records[t] = out
        old = r
        state = st.step(state.ravel()).reshape(state.shape)
    return records, error


def run():
    csr, st = rule(96, "base")
    hashes = {}

    def path(name):
        p = D / name
        hashes[name] = hashlib.sha256(p.read_bytes()).hexdigest()
        return p

    panel = json.loads(path("audit.json").read_text())
    logs = []
    for d, g in ((32, 1), (32, -1), (22, 1)):
        z = np.load(path(f"z{d}_{g}.npy"), allow_pickle=False)
        ref, err = replay(st, z, g, np.zeros((5, 96)), 0.0)
        ret = max(float(abs(q - ref[0]).max()) for q in ref.values())
        print(d, g, "return", err, ret)
        for mode in next(q for q in panel if q["d"] == d and q["g"] == g)["sides"]:
            sign = 1 if mode["half"] > 0 else -1
            v = np.load(path(f"v{d}_{g}_{sign}.npy"), allow_pickle=False)
            p, m = [replay(st, z, g, v, e)[0] for e in (E, -E)]
            for t, scale in (
                (0, 1.0),
                (4, mode["half"]),
                (8, mode["gain"]),
                (256, mode["gain"] ** 32),
            ):
                tangent = (p[t] - m[t]) / (2 * E)
                fit = float(np.sum(tangent * v) / np.sum(v * v))
                predicted = E * scale * (mode["right"] - mode["left"])
                offsets = [
                    float(np.diff(centers(q[t]) - centers(ref[t]))[0]) for q in (p, m)
                ]
                delta = (offsets[0] - offsets[1]) / 2
                logs.append(
                    {
                        "d": d,
                        "g": g,
                        "sign": sign,
                        "t": t,
                        "unforced": err,
                        "return_error": ret,
                        "scale": scale,
                        "fit": fit,
                        "tangent_error": float(abs(tangent - scale * v).max()),
                        "predicted": predicted,
                        "offsets": offsets,
                        "delta": delta,
                    }
                )
                if t == 256:
                    print(sign, scale, fit, predicted, delta)
    require(
        len(logs) == 24
        and all(
            r["unforced"] < 1e-11
            and r["return_error"] < 1e-10
            and r["tangent_error"] < 1e-6
            and abs(r["delta"] - r["predicted"]) < 1e-12
            for r in logs
        ),
        "exchange",
    )
    write("couple_exchange", {"csr": csr.csr_sha256, "hashes": hashes, "rows": logs})
    print(
        max(r["tangent_error"] for r in logs),
        max(abs(r["delta"] - r["predicted"]) for r in logs),
    )


if __name__ == "__main__":
    run()
