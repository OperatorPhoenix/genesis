"""Exact free quadratics at fixed incoming totals, plus finite native flash checks."""

import numpy as np

from .flash import (
    OUT,
    F,
    T,
    build,
    encode,
    flow_pair,
    pack,
    r,
    radius,
    require,
    s,
    transport,
    u,
    v,
    write,
)

h = T * F(201, 10000)


def blank():
    return np.full((2, 64), F(0), object)


def totals(z):
    e, p, n = flow_pair(z, transport(z))
    return np.array([sum(n), sum(e[0]), sum(p[0])])


def local(p, q):
    a = blank()
    a[:, 0] = [F(-303, 500), F(101, 125)]
    a[:, -1] = [p, q]
    return a


def jump(a):
    z = transport(a)
    co, si = (1 - h * h) / (1 + h * h), 2 * h / (1 + h * h)
    z[:, 0] = [[co, -si], [si, co]] @ z[:, 0]
    return totals(z) - totals(a)


def change(p, q):
    return jump(local(p, q))


def remotes():
    for i, sites in enumerate(((9,), (17,), (25, 27))):
        z = blank()
        z[i % 2, list(sites)] = F(1)
        yield z


def solve(m, d):
    a = np.column_stack([m, d])
    for j in range(3):
        pivot = next(k for k in range(j, 3) if a[k, j])
        a[[j, pivot]] = a[[pivot, j]]
        a[j] = a[j] / a[j, j]
        for k in range(3):
            if k != j:
                a[k] -= a[k, j] * a[j]
    return a[:, -1]


def native(st, z, *, return_frame=None):
    n = 128
    x, y = np.zeros((2, n))
    x[32:96], y[32:96] = np.roll(z, 8, axis=1)
    ones = np.ones(n)
    state = pack(
        encode(u * ones, r * ones, r * radius * x, r * radius * y),
        encode(v * ones, s * ones, 0 * ones, 0 * ones),
        0 * ones,
    )
    events = []
    for t in range(65):
        require(state[:, :22].min() > 0, "rails")
        for i in np.flatnonzero(state[:, 22]):
            events.append([t, int(i) - 40, float(state[i, 22])])
        if t == 2 and return_frame is not None:
            return_frame(state)
        if t < 64:
            state = st.step(state.ravel()).reshape(state.shape)
    return events


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    axes = list(remotes())
    m = np.column_stack([totals(z) / totals(z)[0] for z in axes])
    require((m * 100 == [[100, 100, 100], [82, 82, 73], [18, -18, 9]]).all(), "columns")
    # Recover the complete quadratic by polarization, retaining zero coefficients.
    k = change(F(0), F(0))
    x = change(F(1), F(0))
    y = change(F(0), F(1))
    mixed = change(F(1), F(1)) - x - y
    require(
        not k.any()
        and not y.any()
        and not (change(F(-1), F(0)) - x).any()
        and not change(F(0), F(-1)).any(),
        "linear",
    )
    _, A, C = mixed
    B = x[2]
    require(
        not x[:2].any()
        and not mixed[0]
        and A == -9 * h / (25 * (1 + h * h))
        and B == 12 * h * (2 * h * h - 3 * h - 2) / (25 * (1 + h * h) ** 2)
        and C == 3 * h * (3 - 8 * h) / (25 * (1 + h * h)),
        "coefficients",
    )
    target = totals(local(F(1, 25), F(-1, 25))) + m @ np.full(3, F(1, 250), object)
    for i, axis in enumerate(axes):
        for other in axes[:i]:
            require(
                (totals(axis + other) == totals(axis) + totals(other)).all(),
                "independent",
            )
    print(target)
    csr, st = build(128)
    rows = []
    for i, j in [(4, -4), (5, -4), (3, -4), (4, -3), (4, -5)]:
        p, q = F(i, 100), F(j, 100)
        a = local(p, q)
        weights = solve(m, target - totals(a))
        require(
            min(weights) > 0 and (totals(a) + m @ weights == target).all(),
            "positive compensation",
        )
        z = a.astype(float)
        for w, axis in zip(weights, axes):
            require((totals(a + axis) == totals(a) + totals(axis)).all(), "separated")
            require(
                not jump(axis).any() and (jump(a + axis) == jump(a)).all(),
                "unchanged remote",
            )
            z += axis.astype(float) * np.sqrt(float(w / totals(axis)[0]))
        det = -2 * A * B * p * p
        delta = change(p, q)
        events = native(st, z)
        print(
            i,
            j,
            weights.astype(float),
            delta.astype(float),
            float(det),
            events,
            flush=True,
        )
        require(
            det != 0 and (delta == [0, A * p * q, B * p * p + C * p * q]).all(), "rank"
        )
        require(
            len(events) == 1
            and events[0][:2] == [1, 0]
            and abs(events[0][2] - float(h)) < 1e-15,
            "history",
        )
        rows.append(
            {
                "i": i,
                "j": j,
                "weights": list(map(str, weights)),
                "delta": list(map(str, delta)),
                "det": str(det),
                "events": events,
            }
        )
    require(
        rows[1]["delta"][1] == rows[4]["delta"][1]
        and rows[1]["delta"][2] != rows[4]["delta"][2],
        "split",
    )
    require(all(row["events"] == rows[0]["events"] for row in rows), "matched h")
    write(
        "flash_rank",
        {
            "csr": csr.csr_sha256,
            "coefficients": list(map(str, (A, B, C))),
            "target": list(map(str, target)),
            "rows": rows,
        },
    )


if __name__ == "__main__":
    run()
