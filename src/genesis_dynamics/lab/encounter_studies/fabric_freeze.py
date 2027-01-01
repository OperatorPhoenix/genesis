"""Predict reserved signs with the local quotient before native observations."""

import hashlib
import json
from itertools import product

from .guide import bits, coords, history
from .plane import OUT, ROOT, require


def pinned(path, digest):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == digest, "freeze")
    return json.loads(raw)


def inputs():
    return pinned(
        OUT / "fabric_reserved_inputs.json",
        "8689bb7c9098774892b1577fb1a8114a116811813d8dc06c8acb429992400da1",
    )


def theory():
    return pinned(
        ROOT / "work/geodesic_correspondence/grain/audit.json",
        "169d8a5bb823bccd664821609aed8e08b359e2568994a0007ab71d4e7ca95108",
    )


def parts(row):
    return [bits(product((i, i + 2), (j, j + 2))) for i, j in row["anchors"]] + [
        bits([row["pin"]])
    ]


def freeze():
    rows = []
    for case in inputs()["cases"]:
        a, b, c = parts(case)
        actual = history(a ^ b ^ c, 24)
        independent = [
            i ^ j ^ k for i, j, k in zip(*(history(q, 24) for q in (a, b, c)))
        ]
        rows.append(
            {
                "id": case["id"],
                "sign": [sorted(coords(p)) for p in actual],
                "isolates": [sorted(coords(p)) for p in independent],
            }
        )
    data = json.dumps(
        {
            "rows": rows,
            "launches": [
                "uniform A",
                "A + uniform(-.0099,.0099) via default_rng(amplitude_seed), 144x144 row major",
            ],
            "prediction": "both same entire strobe signs g0 to 24, abs magnitude error from A below 1e-12 by g24",
        },
        separators=(",", ":"),
    ).encode()
    path = OUT / "fabric_frozen.json"
    if not path.exists():
        with path.open("xb") as f:
            f.write(data)
    require(path.read_bytes() == data, "sealed predictions")
    print(hashlib.sha256(data).hexdigest())


if __name__ == "__main__":
    freeze()
