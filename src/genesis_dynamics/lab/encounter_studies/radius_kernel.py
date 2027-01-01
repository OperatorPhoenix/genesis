"""One-step merger, frustrated period and finite patches on the same negative rule."""

import numpy as np

from .gap_mode import C, T, encode, pack, require, rule, wave, write
from .latent_turn import direct
from .rail import F, lawstep

R = F(7, 50)
H = F(1, 100)
U = F(6, 5) * R - T


def rotate(x, y, h):
    return ((1 - h * h) * x + 2 * h * y) / (1 + h * h), (
        (1 - h * h) * y - 2 * h * x
    ) / (1 + h * h)


def launch(j, mask):
    r = np.full(len(j), R, object)
    blank = 0 * r
    h = np.array(
        [
            H + (F(1, 500) * (1, 0, -1, 0)[int(i) % 4] if active else 0)
            for i, active in zip(j, mask)
        ],
        object,
    )
    ref = 10 * R * (1 + H * H) / (C + U * (50 * (1 + H * H) + 40 * H))
    l = 1 + h * h
    w = 50 * l + 40 * h
    s = ref * (C - T * w) / (10 * l - F(6, 5) * ref * w)
    x, y = rotate(*rotate((j == 0) * F(1, 20), blank, H), -h)
    return pack(
        encode(r * F(6, 5) - T, r, blank, blank),
        encode(s * F(6, 5) - T, s, s * x, s * y),
        h,
    )


def trial(n, k):
    csr, st = rule(n, "base")
    j = np.arange(n) if k is None else np.arange(n) - n // 2
    mask = np.ones(n, bool) if k is None else abs(j) <= k
    starts = [launch(j, m) for m in (mask & False, mask)]
    p = [direct(wave(v[:, 8:16]))[1] for v in starts]
    exact = [
        np.array(lawstep(csr, v.ravel().tolist()), object).reshape(n, 23)
        for v in starts
    ]
    floor = min(min(v.flat) for v in starts + exact)
    require(floor > 0 and p[0] != p[1], "positive and distinct")
    loc, channel = np.where(exact[0] != exact[1])
    expected = [-k - 1, k + 1] if k is not None else ([] if n == 8 else [0, 8])
    require(j[loc].tolist() == expected and all(channel == 22), "kernel boundary")
    float_step = [st.step(v.astype(float).ravel()).reshape(n, 23) for v in starts]
    err = max(abs(v - w.astype(float)).max() for v, w in zip(float_step, exact))
    require(err < 1e-14, "native replay")
    result = {
        "n": n,
        "k": k,
        "P": list(map(str, p)),
        "deltaP": float(p[1] - p[0]),
        "floor": float(floor),
        "sites": expected,
        "exact_difference": [str(x) for x in (exact[1] - exact[0])[loc, 22]],
        "error": float(err),
        "csr": csr.csr_sha256,
    }
    if k is not None:
        # Round only after the first exact step, avoiding spurious local persistence.
        pair = [v.astype(float) for v in exact]
        trace = []
        for t in range(1, k + 7):
            diff = abs(pair[0] - pair[1])
            require(not diff[abs(j) <= k + 1 - t].any(), "cone")
            require(not diff[[0, -1]].any(), "padding")
            trace.append(
                [
                    t,
                    float(diff[n // 2].max()),
                    float(diff[abs(j) <= 2].max()),
                    float(diff[n // 2, 22]),
                ]
            )
            pair = [st.step(v.ravel()).reshape(n, 23) for v in pair]
        result["trace"] = trace
    print(n, k, floor > 0, expected, result["deltaP"], result.get("trace", [])[-5:-4])
    return result


def run():
    rows = [trial(n, None) for n in (8, 9)] + [
        trial(128, k) for k in (4, 8, 12, 16, 24)
    ]
    write("radius_kernel", {"rows": rows})


if __name__ == "__main__":
    run()
