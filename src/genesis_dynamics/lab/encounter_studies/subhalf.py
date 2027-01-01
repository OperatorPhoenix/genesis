"""Fresh sub-half launches on the frozen random sink graph panel, without new graph selection."""

import json
from fractions import Fraction as F

import numpy as np

from .fabric_freeze import ROOT, pinned
from .random_sink import OUT, C, T, compile_rows, require

BASE = "9edf341966ce8e747f0f5c14be5c52b49365c6b1f36d427b7fdebbf62f41c418"
THEORY = "250c107c032e28d8f288627a15a3dca090be04e544629f74c42b2beaa69fcd9e"


def bound(x, m):
    return max(F(0), m * x * x / (C + m * x * x) - T)


def envelope(m):
    lo, hi = F(1, 4), F(".49")
    scale = 2**50
    result = []
    for _ in range(13):
        result.append((lo, hi))
        lo = F(bound(lo, m) * scale // 1, scale)
        hi = F(-(-bound(hi, m) * scale // 1), scale)
    return result


def run():
    panel = pinned(OUT / "random_sink.json", BASE)
    controls = pinned(
        ROOT / "work/geodesic_correspondence/collective/audit.json", THEORY
    )["controls"]
    bounds = {m: envelope(m) for m in (4, 8)}
    require(
        bounds[8][7][0] < F(".5") < bounds[8][8][0] and bounds[4][-1][1] == 0, "bound"
    )
    require(
        all(
            F(x) <= b[0]
            for x, b in zip(controls["dyadic_rise"], bounds[8][:9], strict=True)
        ),
        "independent lower",
    )
    for name in ("unstable", "stable"):
        l, h = map(F, controls[name])
        require((bound(l, 8) - l) * (bound(h, 8) - h) < 0, "root")
    rows = []
    for graph in panel["rows"]:
        n, k = graph["n"], graph["k"]
        rng = np.random.default_rng([913782, n, k])
        z = rng.uniform(0.25, 0.49, n) * rng.choice([-1.0, 1.0], n)
        parent = np.array(graph["parent"])
        signs = np.array(graph["signs"])
        rec = {"n": n, "k": k, "stock": float(z @ z)}
        for m in (8, 4):
            incoming = [
                [(int(s), m, tuple(map(int, sorted(pair))))]
                for s, pair in zip(signs, parent, strict=True)
            ]
            csr, step = compile_rows(incoming)
            require(csr.csr_sha256 == graph["trials"][str(m)]["csr"], "same graph")
            y = z.copy()
            sym = np.sign(z)
            trace = []
            for t, (lo, hi) in enumerate(bounds[m]):
                low, high = float(abs(y).min()), float(abs(y).max())
                require(
                    low >= float(lo) - 1e-14 and high <= float(hi) + 1e-14, "enclosure"
                )
                if m == 8:
                    require(np.array_equal(np.sign(y), sym), "exact signs")
                trace.append([low, high, int(np.count_nonzero(y))])
                if t < 12:
                    y = step.step(y)
                    sym = signs * sym[parent[:, 0]] * sym[parent[:, 1]]
            rec[m] = trace
        require(rec[8][8][0] > 0.5 and rec[4][-1][2] == 0, "paired control")
        rows.append(rec)
    doc = {
        "base": BASE,
        "theory": THEORY,
        "seed": 913782,
        "bounds": {m: [[str(a), str(b)] for a, b in seq] for m, seq in bounds.items()},
        "rows": rows,
    }
    (OUT / "subhalf.json").write_text(json.dumps(doc))
    from collections import Counter

    print(
        len(rows),
        sum(r["n"] for r in rows),
        float(bounds[8][8][0]),
        min(r[8][8][0] for r in rows),
    )
    for m in (8, 4):
        print(
            m,
            Counter(
                next(
                    i
                    for i, (l, h, _) in enumerate(r[m])
                    if (l > 0.5 if m == 8 else h == 0)
                )
                for r in rows
            ),
        )


if __name__ == "__main__":
    run()
