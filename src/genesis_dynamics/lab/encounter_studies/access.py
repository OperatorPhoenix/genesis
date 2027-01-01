"""Matched 3210 launch controls. Only the observation code knows the test rays."""

import numpy as np

from .slow import OUT, build, digest, m, require, write


def advance(st, a):
    return st.step(a.ravel()).reshape(a.shape)


def track(st, a, T, channel=3):
    x = len(a) // 2
    b = a.copy()
    b[x, channel] *= -1
    spots = (1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)
    first = {}
    last = [0, 0, 0]
    reach = [0, 0, 0]
    margin = []
    decoder = []
    ends = []
    active = [0, 0]
    for t in range(1, T + 1):
        a, b = advance(st, a), advance(st, b)
        d = abs(a - b).max(1)
        require(
            not d[: x - 2 * t].any() and not d[x + 2 * t + 1 :].any(), "stencil reach"
        )
        for j, r in enumerate((1e-9, 0.1, 0.5)):
            ids = np.flatnonzero(d > r)
            if ids.size:
                last[j] = t
                reach[j] = max(reach[j], int(abs(ids - x).max()))
        for distance in spots:
            if (
                distance <= T
                and distance not in first
                and abs(a[x + distance, 3] - b[x + distance, 3]) > 0.5
            ):
                first[distance] = t
        if t >= 16:
            decoder.append(float(min(-a[x + t, 3] - 0.5, b[x + t, 3] + 0.5)))
        if t >= 16:
            margin.append(float(abs(a[x + t, 3] - b[x + t, 3])))
        if t in spots or t == T:
            ends.append(
                [
                    t,
                    float(a[x + t, 3]),
                    float(b[x + t, 3]),
                    int((d > 0.5).sum()),
                    int(abs(np.flatnonzero(d > 0.5) - x).max(initial=0)),
                ]
            )
        for i, q in enumerate((a, b)):
            if q.any():
                active[i] = t
        if not a.any() and not b.any():
            break
    return {
        "decoder": min(decoder, default=0.0),
        "first": first,
        "last": last,
        "reach": reach,
        "ray_min": min(margin, default=0.0),
        "ends": ends,
        "active": active,
    }


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 4160
    x = n // 2
    csr, st = build(n)
    a = m.seed(111, n, x)
    cold = track(st, a, 1024)
    for _ in range(320):
        a = advance(st, a)
    a = np.roll(a, -320, axis=0)
    formed = track(st, a, 1024)
    u = a.copy()
    for _ in range(24):
        u = advance(st, u)
    require(np.array_equal(u, np.roll(a, 24, axis=0)), "translated recurrence")
    support = (np.flatnonzero(a.any(1)) - x).tolist()
    print(cold, formed, support, flush=True)
    require(cold["decoder"] > 0.15 and formed["decoder"] > 0.15, "read")
    write(
        "access",
        {
            "csr": csr.csr_sha256,
            "cold": cold,
            "formed": formed,
            "support": support,
            "profile": digest(a),
        },
    )


if __name__ == "__main__":
    main()
