"""Independent-coordinate launch box, free packets, basin and guard controls."""

import numpy as np

from .product import (
    OUT,
    C,
    F,
    T,
    build,
    decode,
    encode,
    incoming,
    require,
    transport,
    wave,
    write,
)


def box(w):
    n = 5
    u = np.full(n, F(144, 1000), object)
    r = np.full(n, F(12, 100), object)
    x = np.array([F(1, 100), 0, 0, 0, 0])
    y = np.array([0, 0, F(1, 100), 0, 0])
    center = encode(u, r, x, y).ravel()
    eps = F(1, 10**6)
    intervals = []
    for row in incoming(n, w):
        dl = dh = C
        sl = sh = F(0)
        for sign, m, (i, j) in row:
            a = m * (center[i] - eps) * (center[j] - eps)
            b = m * (center[i] + eps) * (center[j] + eps)
            dl += a
            dh += b
            sl += min(sign * a, sign * b)
            sh += max(sign * a, sign * b)
        intervals.append((sl / dh - T, sh / dl - T))
    require(min(a for a, b in intervals) > 0, "active")
    norm = 0
    for j in range(n):
        q = intervals[j * 8 : j * 8 + 8]
        l, h = zip(*q)
        low = (l[0] - h[1]) / 2
        high = (h[0] - l[1]) / 2
        require(low > F(1, 10) and high < F(3, 20), "radius")
        require(
            (l[0] + l[1]) / (2 * high) > F(1199, 1000)
            and (h[0] + h[1]) / (2 * low) < F(121, 100),
            "ratio",
        )
        norm += sum(
            (max(h[k] - l[k + 1], h[k + 1] - l[k]) / (2 * low)) ** 2 for k in (4, 6)
        )
    require(norm < F(1, 25), "launch norm")
    return float(norm)


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    results = []
    n = 32
    for w in (0, 1):
        csr, st = build(n, w)

        def tick(z, st=st):
            return st.step(z.ravel()).reshape(z.shape)

        rng = np.random.default_rng(1290)
        r = rng.uniform(0.101, 0.149, n)
        u = r * rng.uniform(1.1991, 1.2099, n)
        psi = rng.uniform(-1, 1, (2, n))
        psi *= 0.199 / np.linalg.norm(psi)
        z = encode(u, r, *(psi * r))
        empty = encode(u, r, np.zeros(n), np.zeros(n))
        delta = [0.0, 0.0]
        err = 0.0
        states = []
        for t in range(4097):
            a, b, x, y = decode(z)
            ae, be, _, _ = decode(empty)
            delta = [
                max(delta[0], float(abs(a - ae).max())),
                max(delta[1], float(abs(b - be).max())),
            ]
            empty = tick(empty)
            require(
                z.min() > 0
                and min(b) >= 0.1
                and max(b) <= 0.15
                and min(a / b) >= 1.199
                and max(a / b) <= 1.21,
                "tube",
            )
            err = max(err, float(abs(wave(z) - psi).max()))
            if t in (0, 1, 64, 512, 4096):
                states.append(
                    [
                        t,
                        float(np.ptp(b)),
                        float(np.sum(x * x + y * y)),
                        float(min(b)),
                        float(max(b)),
                    ]
                )
            z = tick(z)
            psi = transport(psi)
        require(err < 1e-10, "free")
        cases = []
        for kind in ("jitter", "positive", "signed", "low", "over"):
            entries = []
            exits = []
            for _ in range(32):
                raw = rng.uniform(-1, 1, (n, 8))
                z = encode(u, r, np.zeros(n), np.zeros(n)) + 0.001 * raw
                if kind == "positive":
                    z = abs(raw)
                if kind == "signed":
                    z = raw
                if kind == "low":
                    z = encode(0.3 * u, 0.3 * r, 0.01 * r, 0.01 * r)
                if kind == "over":
                    z[0, 4] += 0.17
                    z[0, 5] -= 0.17
                hit = None
                fail = None
                for t in range(1, 65):
                    z = tick(z)
                    if fail is None and z.min() <= 0:
                        fail = t
                    if z.min() > 0:
                        a, b, x, y = decode(z)
                        if (
                            min(b) >= 0.1
                            and max(b) <= 0.15
                            and min(a / b) >= 1.199
                            and max(a / b) <= 1.21
                            and np.linalg.norm(wave(z)) <= 0.2
                            and abs(encode(a, b, x, y) - z).max() < 1e-13
                        ):
                            hit = t
                            break
                    if not z.any():
                        break
                entries.append(hit)
                exits.append(fail)
                if kind == "low":
                    break
            cases.append({"kind": kind, "entries": entries, "exits": exits})
            print(
                w, kind, sum(t is not None for t in entries), len(entries), flush=True
            )
        print(w, err, states[-1], box(w), flush=True)
        results.append(
            {
                "w": w,
                "csr": csr.csr_sha256,
                "error": err,
                "feedback": delta,
                "trace": states,
                "cases": cases,
                "box": box(w),
            }
        )
    write("product_trials", results)


if __name__ == "__main__":
    run()
