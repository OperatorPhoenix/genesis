"""Sealed two-sided clock panel. Only scalar interior data leave this module before pin."""

import hashlib
import json
import secrets

import numpy as np

from .gap_release import start
from .two_port import OUT, M, fixed, materialize, require, rule, wave

ORDER = OUT.parent / "engine" / "body_order.json"
J = np.arange(2 * M) - M
BODY = abs(J) <= 16


def launches():
    raw = start(2 * M)
    _, r, _, s = fixed(0)
    zero = np.zeros((2, len(J)))
    quiet = materialize((r * np.ones(len(J)), s * np.ones(len(J)), 0.0 * J, zero, zero))
    base = np.where(BODY[:, None], raw, quiet)
    require(
        not wave(base[:, 8:16]).any() and not wave(base[:, :8])[:, ~BODY].any(), "dark"
    )
    yield "baseline", base
    for name, mask in [
        ("parity", J % 2 == 0),
        ("center", J == 0),
        ("blocks", J % 4 < 2),
    ]:
        v = base.copy()
        for i in (4, 6):
            v[mask, i : i + 2] = base[mask, i : i + 2][:, ::-1]
        yield name, v
    x, y = wave(base[:, :8])
    r = (base[:, 0] - base[:, 1]) / 2
    u = (base[:, 0] + base[:, 1]) / 2
    theta = np.random.default_rng(7487).uniform(-np.pi, np.pi, len(J))
    for name, angle in [
        ("single", 0.73 * (J == -1)),
        ("mirror", -0.73 * (J == 1)),
        ("chirp", 0.51 * J * (abs(J) <= 6)),
        ("mixed", theta * (abs(J) <= 5)),
    ]:
        c, d = np.cos(angle), np.sin(angle)
        v = base.copy()
        for i, z in [(4, c * x - d * y), (6, d * x + c * y)]:
            v[:, i] = u + r * z
            v[:, i + 1] = u - r * z
        yield name, v


def replay(st, v, frames=None):
    out = []
    powers = []
    refs = []
    outside = 0.0
    floor = 1.0
    flux = np.zeros((2, 3))
    cuts = np.array([8, 16, 24])
    for t in range(165):
        a, b = wave(v[:, :8]), wave(v[:, 8:16])
        floor = min(floor, float(v[:, :22].min()))
        h = v[:, 22]
        outside = max(outside, float(h[~BODY].max()))
        require(
            not h[[0, -1]].any()
            and abs(a[:, [0, -1]]).max() < 1e-12
            and abs(b[:, [0, -1]]).max() < 1e-12,
            "halo",
        )
        refs.append(np.stack((h[BODY], (v[BODY, 0] - v[BODY, 1]) / 2)))
        if t % 2 == 0:
            if frames is not None and t <= 160:
                frames.append(v.copy())
            out.append(a)
            p = (a * a).sum(0)
            powers.append(p[BODY])
            if t == 0:
                initial = p
            for i, sign in enumerate((-1, 1)):
                observed = np.array([(p - initial)[sign * J > d].sum() for d in cuts])
                require(abs(observed - flux[i]).max() < 1e-11, "partial flux")
                k = M + sign * cuts
                flux[i] += a[i ^ 1, k] ** 2 - a[i, k + sign] ** 2
            require(
                abs(p.sum() - initial.sum()) < 1e-11 and abs(b).max() < 1e-12, "power"
            )
        if t < 164:
            v = st.step(v.ravel()).reshape(v.shape)
    require(floor > 0, "rails")
    return (
        np.array(out),
        np.array(powers),
        np.array(refs),
        {"exterior_h": outside, "floor": floor},
    )


def panel():
    cases = list(launches())
    if not ORDER.exists():
        with ORDER.open("x") as f:
            json.dump([secrets.token_hex(6) for _ in cases], f)
    ids = json.loads(ORDER.read_text())
    require(len(set(ids)) == len(cases) == len(ids), "ids")
    _, st = rule(2 * M, "base")
    initial = (wave(cases[0][1][:, :8]) ** 2).sum(0)
    for key, (name, v) in sorted(zip(ids, cases)):
        require(abs((wave(v[:, :8]) ** 2).sum(0) - initial).max() < 1e-14, "matched")
        a, p, refs, checks = replay(st, v)
        yield (
            {
                "id": key,
                "n": p.tolist(),
                "h": refs[:, 0].tolist(),
                "r": refs[:, 1].tolist(),
            },
            name,
            a,
            checks,
        )


def inputs():
    rows = []
    peak = 0
    for row, _, _, _ in panel():
        rows.append(row)
        peak = max(peak, sum(row["n"][0]) - sum(row["n"][80]))
    require(peak > 0.1, "release")
    raw = json.dumps({"rows": rows}, allow_nan=False).encode()
    path = OUT / "body_inputs.json"
    if path.exists():
        require(path.read_bytes() == raw, "pinned")
    else:
        path.write_bytes(raw)
    ids = json.loads(ORDER.read_text())
    b = []
    signed = {}
    for key, (_, v) in sorted(zip(ids, launches(), strict=True)):
        signed[key] = wave(v[:, :8])[:, BODY]
        b.append({"id": key, "s": ((v[BODY, 8] - v[BODY, 9]) / 2).tolist()})
    archive = ORDER.with_name("body_signed.npz")
    if archive.exists():
        with np.load(archive, allow_pickle=False) as old:
            require(
                set(old.files) == set(signed)
                and all(np.array_equal(old[k], v) for k, v in signed.items()),
                "signed replay",
            )
    else:
        np.savez(archive, **signed)
    extra = json.dumps({"rows": b}, allow_nan=False).encode()
    second = OUT / "body_b.json"
    if second.exists():
        require(second.read_bytes() == extra, "rB pinned")
    else:
        second.write_bytes(extra)
    print(hashlib.sha256(raw).hexdigest(), hashlib.sha256(extra).hexdigest())


if __name__ == "__main__":
    inputs()
