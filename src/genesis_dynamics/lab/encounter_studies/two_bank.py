"""Native 23-register two-stage transport. Signed local rotation and field."""

import numpy as np

from .product import (
    OUT,
    C,
    F,
    T,
    compile_rows,
    decode,
    encode,
    incoming,
    require,
    transport,
    wave,
    write,
)
from .rail import lawstep


def native_rows(n, emit=True, angle=True):
    rows = []
    src = incoming(n, 0)
    for j in range(n):
        b = 23 * j
        h = b + 22
        for dst in range(8):
            d = (-1) ** dst
            row = []
            for suffix in ((), (h, h)):
                signs = [
                    1,
                    d if dst < 4 else 0,
                    d if dst // 2 == 2 else 0,
                    d if dst // 2 == 3 else 0,
                    0,
                ]
                if suffix:
                    signs[2] *= -1
                    signs[3] *= -1
                for k in range(10):
                    sign = signs[k // 2] * (-1) ** k
                    if not angle and k in range(4, 8):
                        sign = d * (-1) ** k if dst // 2 == k // 2 else 0
                    row.append((sign, (6, 5, 5, 5, 4)[k // 2], (b + 8 + k,) + suffix))
            for k in (4, 5, 6, 7, 10, 11, 12, 13):
                cross = (
                    1
                    if k in (4, 5, 10, 11) and dst // 2 == 3
                    else -1
                    if k in (6, 7, 12, 13) and dst // 2 == 2
                    else 0
                )
                row.append((cross * d * (-1) ** k * int(angle), 5, (b + 8 + k, h)))
            rows.append(row)
        for dst in (0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 4, 5, 6, 7):
            rows.append(
                [
                    (s, m, tuple(23 * (k // 8) + k % 8 for k in ids))
                    for s, m, ids in src[8 * j + dst]
                ]
            )
        row = [(1, 1, (23 * ((j + i) % n) + 22,)) for i in (-1, 1)]
        for i in (b + 4, b + 6):
            row.extend(
                [
                    (int(emit), 4, (i, i)),
                    (int(emit), 4, (i + 1, i + 1)),
                    (-int(emit), 8, (i, i + 1)),
                ]
            )
        rows.append(row)
    return rows


def build(n, emit=True, angle=True):
    return compile_rows(native_rows(n, emit, angle))


def pack(a, b, h):
    return np.column_stack([a, b, b[:, [0, 1, 4, 5, 6, 7]], h])


def oracle(z, emit=True, angle=True):
    u, r, x, y = decode(z[:, :8])
    v, s, c, d = decode(z[:, 8:16])
    h = z[:, 22]
    exact = z.dtype == object
    lc, tau = (C, T) if exact else (float(C), float(T))
    db = lc + 152 * np.roll(u, 1) * np.roll(u, -1)
    ra = np.roll(r, 1) * np.roll(r, -1)
    rb = 40 * ra / db
    xs, ys = transport(wave(z[:, :8]))
    b = encode(48 * ra / db - tau, rb, rb * xs, rb * ys)
    da = lc + 50 * v * (1 + h * h) + 40 * v * h
    rn = 10 * s * (1 + h * h) / da
    p = h if angle else 0 * h
    a = encode(
        12 * s * (1 + h * h) / da - tau,
        rn,
        rn * ((1 - p * p) * c - 2 * p * d) / (s * (1 + p * p)),
        rn * ((1 - p * p) * d + 2 * p * c) / (s * (1 + p * p)),
    )
    neighbors = np.roll(h, 1) + np.roll(h, -1)
    hn = np.maximum(
        0,
        (neighbors + 16 * int(emit) * (x * x + y * y)) / (lc + neighbors + 32 * u * u)
        - tau,
    )
    return pack(a, b, hn)


def rational():
    csr, _ = build(5)
    a = np.array(
        [
            [F(int(i), 1000) for i in row]
            for row in np.random.default_rng(74).integers(-9, 10, (9, 5))
        ],
        object,
    )
    z = pack(
        encode(F(15, 100) + a[0], F(1, 8) + a[1], a[2], a[3]),
        encode(F(15, 100) + a[4], F(1, 8) + a[5], a[6], a[7]),
        abs(a[8]),
    )
    for _ in range(3):
        v = np.array(lawstep(csr, z.ravel().tolist()), object).reshape(z.shape)
        require((v == oracle(z)).all() and min(v[:, :22].flat) > 0, "full exact")
        z = v
    return csr.csr_sha256


def run(gap=13):
    require(gap in (13, 16), "audited gaps")
    OUT.mkdir(parents=True, exist_ok=True)
    cert = rational()
    n = 48
    o = 16
    logs = []
    for emit, angle in ((True, True), (False, True), (True, False)):
        csr, st = build(n, emit, angle)
        worlds = []
        for mask in range(4):
            u = np.full(n, 0.15)
            r = np.full(n, 0.125)
            x = np.zeros(n)
            y = x.copy()
            x[o] = 0.0225 * (mask & 1)
            y[o + gap] = 0.0225 * (mask >> 1)
            worlds.append(pack(encode(u, r, x, y), encode(u, r, x * 0, y * 0), x * 0))
        trace = []
        for t in range(gap + 1):
            bank = slice(8, 16) if t % 2 else slice(0, 8)
            z, l, r, b = [wave(v[:, bank]) for v in worlds]
            contrast = b - l - r + z
            ix = np.array([o + (t + 1) // 2, o + gap - (t + 1) // 2])
            overlap = np.flatnonzero(
                np.any(abs(l) > 1e-12, axis=0) & np.any(abs(r) > 1e-12, axis=0)
            )
            radius = (t + 1) // 2
            idx = np.arange(n)
            spill = max(
                float(abs(left[:, abs(idx - anchor) > radius]).max())
                for left, anchor in ((l, o), (r, o + gap))
            )
            require(spill < 1e-12, "cone")
            if t < gap - 1:
                require(2 * radius < gap and not overlap.size, "separation")
            h = worlds[3][ix, 22] - np.array(
                [worlds[j][i, 22] for j, i in enumerate(ix, 1)]
            )
            tips = (b[:, ix] ** 2).sum(0)
            free = ((l + r - z)[:, ix] ** 2).sum(0)
            delta = tips - free
            outside = ix + np.array([-2, 2])
            delta_outer = (b[:, outside] ** 2 - (l + r - z)[:, outside] ** 2).sum(0)
            record = {
                "t": t,
                "outer": delta_outer.tolist(),
                "spill": spill,
                "sites": (ix - o).tolist(),
                "overlap": (overlap - o).tolist(),
                "h": h.tolist(),
                "wave": contrast[:, ix].tolist(),
                "change": delta.tolist(),
                "free": free.tolist(),
                "mixed": float(abs(contrast).max()),
            }
            trace.append(record)
            if gap - 5 <= t < gap:
                print(emit, angle, record, flush=True)
            for i, v in enumerate(worlds):
                w = st.step(v.ravel()).reshape(v.shape)
                require(
                    abs(w - oracle(v, emit, angle)).max() < 1e-13
                    and w[:, :22].min() > 0,
                    "paired",
                )
                worlds[i] = w
        if gap == 16:
            require(trace[15]["overlap"] == [8], "first overlap")
            if emit and angle:
                require(
                    all(max(map(abs, row["h"])) < 1e-12 for row in trace[:11])
                    and min(trace[11]["h"]) > 5e-7,
                    "same class field",
                )
                require(
                    max(row["mixed"] for row in trace[:12]) < 1e-12
                    and trace[12]["mixed"] > 1e-8,
                    "same class turn",
                )
                for row in trace[13:15]:
                    require(
                        max(row["change"]) < -1.9e-10 and min(row["outer"]) > 1.9e-10,
                        "same class redistribution",
                    )
            else:
                require(
                    max(row["mixed"] for row in trace[:15]) < 1e-12, "same class cut"
                )
        elif emit and angle:
            require(
                all(max(abs(q) for q in row["h"]) < 1e-12 for row in trace[:9])
                and min(trace[9]["h"]) > 3e-6,
                "arrival",
            )
            require(
                max(row["mixed"] for row in trace[:10]) < 1e-12
                and trace[10]["mixed"] > 1e-7,
                "turn",
            )
            require(
                max(trace[11]["change"]) < -3e-9 and min(trace[11]["outer"]) > 3e-9,
                "power",
            )
        else:
            require(max(row["mixed"] for row in trace[:12]) < 1e-12, "cut")
        logs.append(
            {"csr": csr.csr_sha256, "emit": emit, "angle": angle, "trace": trace}
        )
    write("two_bank" if gap == 13 else "same_class", {"exact": cert, "logs": logs})


if __name__ == "__main__":
    run()
    run(16)
