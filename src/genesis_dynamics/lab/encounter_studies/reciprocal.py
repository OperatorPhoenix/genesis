"""Carry with signed local wave-power feedback, matched absolute loads."""

import numpy as np

from .rail import (
    OUT,
    C,
    F,
    T,
    compile_rows,
    incoming,
    lawstep,
    pack,
    require,
    vectors,
    write,
)
from .rail_trials import background, shifted

U = (
    2
    * (10 - float(C) - 10 * float(T))
    / (36 + np.sqrt(36**2 + 32 * (10 - float(C) - 10 * float(T))))
)
R = U / 2 + 2.5 * float(T)


def build(n, sign):
    rows = incoming(n)
    for j, row in enumerate(rows):
        for i in (4, 8):
            a = 12 * (j // 12) + i
            row.extend(
                [(sign, 1, (a, a)), (sign, 1, (a + 1, a + 1)), (-sign, 2, (a, a + 1))]
            )
    return compile_rows(rows)


def exact(sign):
    csr, _ = build(5, sign)
    u = [F(227, 1000)] * 5
    r = [F(113, 1000)] * 5
    x = [F(1, 20), 0, 0, 0, 0]
    y = [0, 0, F(1, 40), 0, 0]
    z = pack(u, r, x, y)
    start = sum((a * a + b * b) / v**2 for a, b, v in zip(x, y, r))
    trace = []
    for t in range(4):
        D = [
            C + 18 * u[j] + 4 * r[j] + 8 * (u[j - 1] + u[(j + 1) % 5]) + 8 * u[j] ** 2
            for j in range(5)
        ]
        v = [
            (8 * a + 4 * b + 4 * sign * (c * c + d * d)) / g - T
            for a, b, c, d, g in zip(u, r, x, y, D)
        ]
        r = [10 * a / b for a, b in zip(r, D)]
        l = x[-1:] + x[:-1]
        k = y[1:] + y[:1]
        x = [(6 * a - 8 * b) / g for a, b, g in zip(l, k, D)]
        y = [(8 * a + 6 * b) / g for a, b, g in zip(l, k, D)]
        z = lawstep(csr, z)
        u = v
        require(z == pack(u, r, x, y) and min(z) > 0, "exact")
        value = sum((a * a + b * b) / v**2 for a, b, v in zip(x, y, r))
        if t < 2 or not sign:
            require(value == start, "early")
        if t == 2 and sign:
            require(value != start, "third")
        trace.append(float(value / start))
    return trace


def seed(n, amp, kind):
    x = np.full(n, amp)
    if kind == "packet":
        x[1:] = 0
    if kind == "equal":
        x /= np.sqrt(n)
    if kind == "stripe":
        x *= np.tile([1, 1, -1, -1], n // 4)
    return np.array(pack(np.full(n, U), np.full(n, R), x, np.zeros(n))).reshape(n, 12)


def advance(st, q):
    return st.step(q.ravel()).reshape(q.shape)


def simulate(st, amp, kind, ticks=2048):
    n = 24
    z = seed(n, amp, kind)
    logs = []
    fail = None
    err = 0.0
    floor = 1.0
    for t in range(ticks + 1):
        if z.min() <= 0:
            fail = t
            break
        floor = min(floor, float(z.min()))
        v, x, y = vectors(z).T
        u = z[:, :2].mean(1)
        k = x * x + y * y
        D = background(z) + 8 * u * u
        if t in (0, 1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512, 1024, ticks):
            logs.append(
                [
                    t,
                    float(u[0]),
                    float(v[0]),
                    float(k.sum()),
                    float((k / v**2).sum()),
                    float(np.max(abs(10 / D - 1))),
                    float(np.ptp(u)),
                    float(np.ptp(v)),
                ]
            )
        if t == ticks:
            break
        old = z
        z = advance(st, z)
        if z.min() > 0:
            err = max(
                err,
                float(
                    abs(
                        (vectors(z)[:, 1:] ** 2).sum(1) - shifted(old) * (10 / D) ** 2
                    ).max()
                ),
            )
    require(err < 1e-12, "gain")
    return {
        "amp": amp,
        "kind": kind,
        "trace": logs,
        "fail": fail,
        "minrail": floor,
        "gain_error": err,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for sign in (0, 1, -1):
        csr, st = build(24, sign)
        ref = exact(sign)
        print("exact", sign, ref, flush=True)
        logs = []
        for kind in ("uniform", "packet", "equal", "stripe"):
            for amp in (0.04, 0.12, 0.2):
                r = simulate(st, amp, kind)
                a = r["trace"][0]
                b = r["trace"][-1]
                print(
                    sign,
                    kind,
                    amp,
                    r["fail"],
                    b[3] / a[3],
                    b[4] / a[4],
                    b[5],
                    flush=True,
                )
                logs.append(r)
        rows.append({"sign": sign, "exact": ref, "csr": csr.csr_sha256, "logs": logs})
    write("reciprocal", {"U": U, "R": R, "rows": rows})


if __name__ == "__main__":
    run()
