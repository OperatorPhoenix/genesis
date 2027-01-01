"""Independent signed receiver construction, exact spot checks and transient words."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product

import numpy as np

from ..kernel import law
from ..runtime import require
from .audit import write
from .screen import OUT

C = F(16, 11)
T = F(1, 2**20)
CENTER = [
    F(i, 100) for i in [25, 25, 5, 5, 15, 15, 15, 15] + [5] * 4 + [1] * 4 + [3] * 8
]


def compile_rows(rows):
    csr = law.compile_incoming_to_csr(len(rows), rows)
    law.ConstraintAuditor.audit(csr)
    return csr, law.FastCSRStepperF64(csr)


def rotation():
    rows = []
    for i in range(8):
        rows.append([(int((j - 8) // 4 == i // 2), 8, (j,)) for j in range(8, 24)])
    for k in range(4):
        terms = []
        for offset, weights in ((0, (5, 1, 3, 3)), (4, (1, 5, 3, 3))):
            for a, b in ((0, 0), (2, 2), (0, 2)):
                for j, (u, v) in enumerate(
                    ((0, 0), (0, 1), (1, 1) if a == b else (1, 0))
                ):
                    sign = (1 if a == b else -1) * int(2 * j < weights[k])
                    terms.append(
                        (
                            sign,
                            (1, 2, 2)[j] * (1 if a == b else 2),
                            (offset + a + u, offset + b + v),
                        )
                    )
        for i, j in product((0, 2), (4, 6)):
            terms.append(((0, 0, 1, -1)[k] * (1 if j - i == 4 else -1), 4, (i, j)))
        rows.extend([terms] * 4)
    return rows


def shrink(s, d):
    return max(0, s / d - T) + min(0, s / d + T)


def scalar(x):
    return shrink(24 * x - 168 * x * x, C + 24 * abs(x) + 168 * x * x)


def certify(rows, csr):
    # Interval extension through the actual off-diagonal launch, before copies agree.
    bounds = []
    for row in rows:
        sl = su = F(0)
        dl = du = C
        for sign, w, ids in row:
            l = h = F(w)
            for i in ids:
                l *= CENTER[i] - F(1, 10000)
                h *= CENTER[i] + F(1, 10000)
            sl += min(sign * l, sign * h)
            su += max(sign * l, sign * h)
            dl += l
            du += h
        require(sl > du * T, "positive")
        bounds.append((sl / du - T, su / dl - T))
    intervals = []
    for idx, minimum, ratio in (
        (range(0, 8, 2), F(1, 10), 10),
        (range(8, 24, 4), F(1, 100), 5),
    ):
        lo, hi = zip(*(bounds[i] for i in idx))
        lower = lo[0] - hi[1]
        upper = hi[0] - lo[1] + max(hi[2] - lo[3], hi[3] - lo[2])
        require(
            lower >= minimum
            and min(lo) >= upper / ratio
            and max(hi[0] + hi[1], hi[2] + hi[3]) <= 2 * lower,
            "entry",
        )
        intervals.append([str(lower), str(upper)])
    z = CENTER
    for _ in range(4):
        u, v = z[:8:2], z[8::4]
        x, y = u[0] - u[1], u[2] - u[3]
        a, b = u[0] + u[1], u[2] + u[3]
        den = C + 5 * (a * a + b * b) + 4 * a * b
        h = 3 * (x * x + y * y)
        p = 2 * (x * x - y * y)
        q = 4 * x * y
        target = [32 * t / (C + 32 * sum(v)) - T for t in v for _ in range(2)] + [
            t / den - T for t in (h + p, h - p, h + q, h - q) for _ in range(4)
        ]
        z = law.step_exact_fraction(csr, z)
        require(z == target, "exact rotation")
    require(
        F(4, 100) / (C + F(56, 100)) > F(1, 100) > 20 * T
        and F(32, 100) / (C + F(128, 100)) > F(1, 10) > 10 * T,
        "sector",
    )
    return intervals


def branch():
    row = [(1, 4, (i,)) for i in range(6)] + [
        (-1, 8, t) for t in combinations_with_replacement(range(6), 2)
    ]
    csr, st = compile_rows([row] * 6)
    require(st.n_edges == 162, "six")
    z = [F(j, 19) for j in (-4, 2, 3, 1, -2, 4)]
    s = sum(z)
    a = sum(map(abs, z))
    q = sum(v * v for v in z)
    require(
        law.step_exact_fraction(csr, z)
        == [shrink(4 * (s - s * s - q), C + 4 * (a + a * a + q))] * 6,
        "collapse",
    )
    l, r, u = F(1, 50), F(9, 100), F(1, 7)
    require(scalar(l) > u and scalar(r) > u and scalar(0) == scalar(u) == 0, "cover")
    # Bisection in parallel, different from solving the inverse quadratic.
    n = 10
    words = ((np.arange(2**n)[:, None] >> np.arange(n)[::-1]) & 1).astype(bool)
    y = np.full(len(words), float(u) / 2)
    for bits in words.T[::-1]:
        low = np.where(bits, float(r), 0.0)
        high = np.where(bits, float(u), float(l))
        for _ in range(55):
            x = (low + high) / 2
            smaller = (
                (24 * x - 168 * x * x) / (float(C) + 24 * x + 168 * x * x) - float(T)
                < y
            ) ^ bits
            low = np.where(smaller, x, low)
            high = np.where(smaller, high, x)
        y = (low + high) / 2
    results = []
    for noise in (0.0, 1e-12, 1e-8, 1e-4):
        rng = np.random.default_rng(171)
        passed = 0
        for start, word in zip(y, words):
            z = start + rng.uniform(-noise, noise, 6)
            ok = True
            for bit in word:
                ok &= bool(
                    float(r) <= z[0] <= float(u) if bit else 0 <= z[0] <= float(l)
                )
                z = st.step(z)
            passed += int(ok)
        results.append([noise, passed])
    require(results[0][1] == 1024, "words")
    panels = {}
    for name in ("signed", "positive", "diagonal"):
        rng = np.random.default_rng(733)
        z = rng.random((4096, 6))
        if name == "signed":
            z = 2 * z - 1
        if name == "diagonal":
            z[:] = z[:, :1] / 7
        counts = []
        x = np.array([st.step(v)[0] for v in z])
        live = (x > 0) & (x < float(u))
        for t in range(33):
            counts.append(int(live.sum()))
            v = (24 * x - 168 * x * x) / (float(C) + 24 * abs(x) + 168 * x * x)
            x = np.sign(v) * np.maximum(0, abs(v) - float(T))
            live &= (x > 0) & (x < float(u))
        panels[name] = {
            "counts": counts,
            "negative": int((x < 0).sum()),
            "zero": int((x == 0).sum()),
        }
    return {"csr": csr.csr_sha256, "words": results, "panels": panels}


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = rotation()
    csr, st = compile_rows(rows)
    require(st.n_edges == 480, "rotation")
    intervals = certify(rows, csr)
    result = branch()
    print(
        intervals,
        result["words"],
        [(k, v["counts"][-1]) for k, v in result["panels"].items()],
    )
    write(
        "capacity", {"six": result, "rotation": csr.csr_sha256, "intervals": intervals}
    )


if __name__ == "__main__":
    run()
