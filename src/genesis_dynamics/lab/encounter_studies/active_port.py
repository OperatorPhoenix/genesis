"""Blind active-exterior panel. Same two old exceptions kept for development."""

import hashlib
import json
import secrets

import numpy as np

from .two_port import LOCK, OUT, M, launches, replay, require, rule

ORDER = LOCK.with_name("active_port_order.json")
OLD = {"63aed565a0a9", "f3c7afeb8bb6"}


def fresh():
    for seed, width, d, scale in [
        (8581, 6, 0, 0.055),
        (7923, 11, 2, 0.14),
        (9373, 14, 3, 0.31),
        (4392, 4, 11, 0.25),
        (2437, 21, 0, 0.38),
        (1008, 18, 7, 0.52),
    ]:
        rng = np.random.default_rng(seed)
        w = rng.normal(size=(2, width))
        if seed == 2437:
            w[:, 5:14] = 0
        if seed == 1008:
            w[1] = 0.5 * w[0] + 0.25 * w[1]
        a = np.zeros((2, M * 2))
        a[:, M + 1 - d - width : M + 1 - d] = w * scale / np.linalg.norm(w)
        yield str(seed), a


def panel():
    if not ORDER.exists():
        with ORDER.open("x") as f:
            json.dump([secrets.token_hex(6) for _ in range(6)], f)
    ids = json.loads(ORDER.read_text())
    cases = [
        (k, z)
        for k, z in zip(json.loads(LOCK.read_text()), launches(), strict=True)
        if k in OLD
    ]
    cases += list(zip(ids, fresh(), strict=True))
    require(len({k for k, _ in cases}) == 8, "unique cases")
    _, st = rule(2 * M, "base")
    for key, (name, z) in sorted(cases):
        port = []
        a, checks = replay(st, z, port)
        h, r = np.array(port).T
        require(checks["hmax"] > 0 and max(h) > 0 and min(r) > 0, "active port")
        p = (a[:, :, M + 1 : M + 3] ** 2).sum(1)
        row = {
            "id": key,
            "s1": p[:, 0].tolist(),
            "s2": p[:, 1].tolist(),
            "h": h.tolist(),
            "r": r.tolist(),
        }
        yield row, name, a, checks


def inputs():
    rows = []
    old = json.loads((OUT / "two_port_inputs.json").read_text())["rows"]
    for row, _, _, _ in panel():
        if row["id"] in OLD:
            require({k: row[k] for k in ("id", "s1", "s2")} in old, "same old cases")
        rows.append(row)
    raw = json.dumps({"rows": rows}, allow_nan=False).encode()
    path = OUT / "active_port_inputs.json"
    if path.exists():
        require(path.read_bytes() == raw, "pinned")
    else:
        path.write_bytes(raw)
    print(hashlib.sha256(raw).hexdigest())


if __name__ == "__main__":
    inputs()
