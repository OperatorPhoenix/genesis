"""One-contact charge recovery from three planes of a lifted native state."""

import json
from hashlib import sha256
from types import FunctionType

import numpy as np

from .carrier_conjugate import (
    OUT,
    SNAP,
    contrast,
    energy,
    require,
    section,
    setup,
    write,
)

SHAPE = (16, 12, 4)
DELTA = 0.004


def probe(g, step, raw):
    # Only this new launch is touched. Preserve all native startup roundoff.
    raw = np.tile(raw, (1, 3, 1, 1))
    start = g.banks[0]
    state = contrast(raw, start, 6)
    truth = [
        state[:, 0, :, :2],
        FunctionType(section.__code__, dict(section.__globals__, SH=SHAPE))(state)[-1][
            :, 0, :, :2
        ],
    ]
    for j, i, d in [(1, 2, DELTA), (5, 5, -DELTA)]:
        raw[:, j, :, start + 2 * i : start + 2 * i + 2] += np.array([d, -d])
    low = raw.min()
    fields = []
    error = d_error = 0.0
    bottom = np.inf
    planes = []
    for j, ref in zip([0, 6], truth, strict=True):
        for _ in range(5):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            low = min(low, raw.min())
        pair = contrast(raw[:, [j, 8]], start, 3)
        planes.append(pair)
        diff = pair[:, 0] - pair[:, 1]
        bottom = min(bottom, diff[..., 2].min())
        d_error = max(
            d_error, np.max(abs(diff[..., 2] - DELTA / (4 * (1 - (ref**2).sum(-1)))))
        )
        value = diff[..., :2] / diff[..., 2:]
        fields.append(value)
        error = max(error, np.max(abs(value - ref)))
    a, b = fields
    q = 4 * np.sum(a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0])
    require(
        bottom > 0.00099 and low > 0 and error < 1e-10 and d_error < 1e-12,
        "contact read",
    )
    return {
        "recovered": q,
        "original": energy(state)["charge"] / 3,
        "minimum": low,
        "min_difference": bottom,
        "field_error": error,
        "denominator_error": d_error,
    }, np.stack(planes)


def main():
    base = OUT / "carrier_conjugate.json"
    require(
        sha256(base.read_bytes()).hexdigest()
        == "fda555d8b091982f546c34035be9e932b0c4b20fb8fd88c7edccdd3d3a73670a",
        "inputs",
    )
    source = json.loads(base.read_bytes())
    raw = base.with_suffix(".npz")
    require(
        sha256(raw.read_bytes()).hexdigest() == source["raw_sha256"], "native snapshots"
    )
    build = FunctionType(setup.__code__, dict(setup.__globals__, shape=SHAPE))
    g, step, graph = build()
    rows = []
    records = {}
    with np.load(raw) as data:
        for name in data.files:
            frames = data[name]
            for n in (0, 2, 8, 16, 32):
                row, records[f"{name}_n{n}"] = probe(g, step, frames[SNAP.index(n)])
                rows.append(
                    dict(name=name, n=n, target=source["rows"][name]["Q"], **row)
                )
    err = max(abs(r["recovered"] - r["target"]) for r in rows)
    require(err < 1e-11, "recovered original Q")
    path = OUT / "carrier_planes.npz"
    np.savez_compressed(path, **records)
    print(
        len(rows),
        err,
        max(r["field_error"] for r in rows),
        max(r["denominator_error"] for r in rows),
        min(r["minimum"] for r in rows),
    )
    write(
        "carrier_planes",
        {
            "shape": SHAPE,
            "graph": graph,
            "delta": DELTA,
            "input_sha": source["raw_sha256"],
            "planes_sha": sha256(path.read_bytes()).hexdigest(),
            "axes": "section 1/2, x, y (0 vs 8 then 6 vs 8), z, real/imag/scalar",
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
