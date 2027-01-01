"""Join sealed exterior scores to native exports and archive the rejected input."""

import hashlib

import numpy as np

from .fabric_freeze import OUT, ROOT, pinned, require
from .gap_mode import expected, rule, source, write


def run():
    ref = pinned(
        ROOT / "work/geodesic_correspondence/gapmode/score.json",
        "13ca8935c76316ff7c8fb82dd00fadee5b1e59f5e96953307ac058739efa7ee0",
    )
    pinned(OUT / "gap_readings.json", ref["hashes"]["gap_readings.json"])
    import json

    native = json.loads((OUT / "gap_blind.json").read_text())["rows"]
    for a, b in zip(native, ref["rows"], strict=True):
        require(
            a["id"] == b["id"] and a["result"]["log"][-1]["flux"][-1] == b["measured"],
            "native exterior",
        )
    for key in ref["errors"]:
        errs = np.array([r["delta"][key] for r in ref["rows"]])
        actual = np.array([r["measured"] for r in ref["rows"]])
        require(
            abs(errs).max() == ref["errors"][key]
            and int(((actual + errs).argmax(axis=1) == actual.argmax(axis=1)).sum())
            == ref["direction"][key],
            "scores",
        )
    path = OUT / "gap_original.npy"
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    require(
        digest == "da9ce3364dd8849acf4d791951fff5e708e6dbbff595c3e2627f6d291854f5cb",
        "archive",
    )
    old = np.load(path, allow_pickle=False)
    errors = []
    for z in (old, source()):
        _, st = rule(z.shape[1], "base")
        q = expected(z, 0)
        v = st.step(q.ravel()).reshape(q.shape)
        errors.append(float(abs(v - expected(z, 1)).max()))
    require(errors[0] > 0.00028 and errors[1] < 1e-14, "leak distinction")
    write(
        "gap_review",
        {
            "rejected": digest,
            "tick_one": errors,
            "errors": ref["errors"],
            "direction": ref["direction"],
        },
    )
    print(errors, ref["errors"], ref["direction"])


if __name__ == "__main__":
    run()
