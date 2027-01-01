"""Early local response and late guard exits under the same feedback rule."""

import numpy as np

from .reciprocal import (
    OUT,
    R,
    U,
    advance,
    background,
    build,
    require,
    seed,
    vectors,
    write,
)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = []
    for sign in (-1, 0, 1):
        _, st = build(24, sign)
        weak = []
        for a in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
            z = seed(24, a, "packet")
            one = advance(st, z)
            two = advance(st, one)
            u = one[:, :2].mean(1)
            gain = 10 / (background(one) + 8 * u * u)
            x = vectors(two)[2, 1]
            coeff = [
                float((u[0] - U) / a**2),
                float((gain[0] - 1) / a**2),
                float((gain[1] - 1) / a**2),
                float((x - 0.36 * a) / a**3),
                float((vectors(two)[0, 1] + 0.64 * a) / a**3),
            ]
            weak.append([a, *coeff])
        print(sign, weak[:3], flush=True)
        held = []
        for a in (0.04, 0.12):
            for eps in (0.0, 1e-7):
                q = seed(24, a, "uniform")
                q[0, 4:8] += eps * np.array([1, -1, 1, -1])
                trace = []
                fail = None
                for t in range(16385):
                    if q.min() <= 0:
                        fail = t
                        break
                    if t in (0, 64, 512, 2048, 4096, 8192, 16384):
                        v, x, y = vectors(q).T
                        u = q[:, :2].mean(1)
                        k = x * x + y * y
                        trace.append(
                            [
                                t,
                                float(k.mean() / a**2),
                                float((k / v**2).mean() / (a / R) ** 2),
                                float(np.ptp(k)),
                                float(u.mean()),
                                float(v.mean()),
                                float(q.min()),
                            ]
                        )
                    if t < 16384:
                        q = advance(st, q)
                held.append({"amp": a, "eps": eps, "trace": trace, "fail": fail})
                print(sign, a, eps, fail, trace[-1], flush=True)
        rows.append({"sign": sign, "weak": weak, "held": held})
    require(
        abs(rows[2]["weak"][1][1] - 0.4) < 1e-8
        and abs(rows[0]["weak"][1][1] + 0.4) < 1e-8,
        "response",
    )
    write("reciprocal_weak", rows)


if __name__ == "__main__":
    run()
