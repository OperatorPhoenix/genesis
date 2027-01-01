"""A single shared real source and a fixed local bank. Exact equality cases included."""

import itertools
import json
from fractions import Fraction as F

import numpy as np

from .capacity import C, T, compile_rows, law
from .sign_gate import OUT, require


def run():
    # The only remote coordinate is 0. Every threshold is a local initial value.
    cuts = [F(k, 16) for k in range(-15, 16)]
    n = len(cuts)
    rows = [[(1, 8, (i,))] for i in range(n + 1)]
    rows.extend([[(1, 8, (0,)), (-1, 8, (i,))] for i in range(1, n + 1)])
    csr, step = compile_rows(rows)
    # Solve |x-b| = tau*(C/8+|x|+|b|) independently on each side.
    points = {F(-1): "edge", F(1): "edge"}
    for b in cuts:
        points[b] = "cancellation"
        for side in (-1, 1):
            sign = side if b == 0 else (1 if b > 0 else -1)
            x = (b + side * T * (C / 8 + abs(b))) / (1 - side * sign * T)
            require(abs(x - b) == T * (C / 8 + abs(x) + abs(b)), "boundary")
            points[x] = "boundary"
    ordered = sorted(points)
    for a, b in itertools.pairwise(ordered):
        points[(a + b) / 2] = "interior"
    samples = []
    for x, kind in sorted(points.items()):
        launch = [x, *cuts] + [F(0)] * n
        exact = law.step_exact_fraction(csr, launch)[-n:]
        raw = step.step(np.array(launch, float))[-n:]
        want = [
            (int(x > b) - int(x < b)) * int(abs(x - b) > T * (C / 8 + abs(x) + abs(b)))
            for b in cuts
        ]
        require([int(z > 0) - int(z < 0) for z in exact] == want, "exact row")
        mismatch = np.flatnonzero(np.sign(raw) != want)
        require(kind == "boundary" or not mismatch.size, "away from tie")
        samples.append(
            {
                "x": str(x),
                "kind": kind,
                "exact": "".join("-0+"[v + 1] for v in want),
                "float": "".join("-0+"[int(v) + 1] for v in np.sign(raw)),
                "misses": [[int(i), float(raw[i])] for i in mismatch],
            }
        )
    words = {s["exact"] for s in samples}
    counts = [len(words)] + [len({w.replace("0", tie) for w in words}) for tie in "-+"]
    require(counts == [2 * n + 1, n + 1, n + 1], "monotone thresholds")
    doc = {
        "csr": csr.csr_sha256,
        "local_cuts": list(map(str, cuts)),
        "counts_ternary_zero_negative_zero_positive": counts,
        "B": 1,
        "T": 1,
        "n": n,
        "bound": 264 * n * 192 + 3,
        "samples": samples,
    }
    (OUT / "scalar_fan.json").write_text(json.dumps(doc, indent=2))
    print(
        counts,
        len(samples),
        sum(bool(s["misses"]) for s in samples),
        max(abs(v) for s in samples for _, v in s["misses"])
        if any(s["misses"] for s in samples)
        else 0,
        doc["bound"],
    )


if __name__ == "__main__":
    run()
