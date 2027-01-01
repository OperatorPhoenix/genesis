"""Signed reciprocal triangle with a single supplied input and finite path prefix."""

from fractions import Fraction as F
from itertools import product

import numpy as np

from .triggerport import law, require, write

S = 1 << 224
TAU = F(1, 1 << 20)


def graph():
    rows = [[(1 if i == j else -1, 1, (j,)) for j in range(3)] for i in range(3)]
    rows[0].append((1, 1, (3,)))
    rows.append([])
    for i in range(4, 12):
        rows.append([(1, 1, (j,)) for j in (i - 1, i + 1) if 4 <= j < 12])
    rows[4] += [(1, 1, (0,)), (-1, 1, (1,))]
    csr = law.compile_incoming_to_csr(len(rows), rows)
    audit = law.ConstraintAuditor.audit(csr, strict=True)
    require(audit["passed"], "triangle")
    return rows, csr, audit


def run(rows, csr, step, sgn, amp, jitter, H):
    off = TAU * jitter / 8
    x = [sgn * amp + off, sgn * amp - off, off] + [F()] * 9
    low = x.copy()
    high = x.copy()
    val = np.array(x, dtype=float)
    readings = []
    for n in range(65):
        if n == 15:
            low[3] = high[3] = H
            val[3] = float(H)
        if n in (1, 15, 16, 17, 56, 57, 58, 59, 64):
            readings.append(
                {
                    "n": n,
                    "lower": [str(t) for t in low[:5]],
                    "upper": [str(t) for t in high[:5]],
                    "native": val[:5].tolist(),
                    "diff": [float(low[0] - high[1]), float(high[0] - low[1])],
                    "native_diff": val[0] - val[1],
                }
            )

        # On signed unary rows each output is monotone in each signed summand.
        def endpoint(up, high=high, low=low):
            out = []
            for row in rows:
                terms = [
                    sign * (high if (sign == 1) == up else low)[j]
                    for sign, _, (j,) in row
                ]
                q = sum(terms) / (F(16, 11) + sum(map(abs, terms)))
                v = max(0, q - TAU) + min(0, q + TAU)
                out.append(F(-((-v * S) // 1) if up else (v * S) // 1, S))
            return out

        if n in (0, 15, 16):
            exact = law.step_exact_fraction(csr, low)
            require(
                all(
                    a <= v <= b
                    for a, v, b in zip(
                        endpoint(False), exact, endpoint(True), strict=True
                    )
                ),
                "harness enclosure",
            )
        low, high = endpoint(False), endpoint(True)
        val = step.step(val)
    return {
        "sign": sgn,
        "A": float(amp),
        "jitter": jitter,
        "H": float(H),
        "samples": readings,
    }


def main():
    rows, csr, audit = graph()
    step = law.FastCSRStepperF64(csr)
    runs = [
        run(rows, csr, step, *args)
        for args in product(
            [1, -1],
            [F(1, 5), F(3, 5)],
            [0, 1, -1],
            [F(), F("1e-6"), F("1e-10"), F("1e-25")],
        )
    ]
    write(
        "triangle_wake",
        {
            "sha": csr.csr_sha256,
            "audit": audit,
            "rows": rows,
            "bits": 224,
            "runs": runs,
            "scope": "Single supplied h slot at tick 15; no autonomous detector replay. Eight-site reciprocal path prefix driven at first site by x minus y. Only first five coordinates stored. Jitter times tau/8 on x,z and opposite on y.",
        },
    )
    for h in (0, 1e-6, 1e-10, 1e-25):
        cases = [r["samples"] for r in runs if r["H"] == h]
        print(
            h,
            min(r[2]["diff"][0] for r in cases),
            max(r[2]["diff"][1] for r in cases),
            [r[2]["native_diff"] for r in cases],
            [(r[6]["diff"][0] / r[5]["diff"][1]) if h else 0 for r in cases[:2]],
        )


if __name__ == "__main__":
    main()
