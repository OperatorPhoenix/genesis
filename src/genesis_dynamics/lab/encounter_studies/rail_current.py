"""Independent rational Carry current via adjacent native frames."""

import numpy as np

from .rail import OUT, F, R, U, build, lawstep, pack, require, write

A = F(3, 5)
B = F(4, 5)


def sample(csr, q):
    len(q) // 12
    next_q = lawstep(csr, q)

    def channels(z):
        return [
            [(z[j + i] - z[j + i + 1]) / 2 for j in range(0, len(z), 12)]
            for i in (4, 8)
        ]

    old = channels(q)
    new = channels(next_q)
    return next_q, *flow_pair(old, new)


def flow_pair(old, new):
    n = len(old[0])
    h = []
    p = []
    squared = []
    for j in range(n):
        hj = []
        pj = []
        for z, w in zip(old, new):
            right = z[(j + 1) % n]
            left = z[j - 1]
            v = w[j] - A * (left + right) / 2
            spatial = A * (right - left) / 2
            hj.append((v * v + spatial**2 + (B * z[j]) ** 2) / 2)
            pj.append(-v * spatial)
            require(hj[-1] >= abs(pj[-1]), "local bound")
        h.append(hj)
        p.append(pj)
        squared.append(sum(z[j] ** 2 for z in old))

    def flow(bank):
        return [sum(row) for row in bank], [
            row[0] - bank[(j + 1) % n][1] for j, row in enumerate(bank)
        ]

    return flow(h), flow(p), squared


def moment(z):
    return sum(i * v for i, v in enumerate(z))


def test(csr, z, ticks):
    n = len(z)
    predicted_e = predicted_p = F(0)
    for i in range(n):
        xl, yl = z[i - 1]
        xr, yr = z[(i + 1) % n]
        dx = A * (xr - xl) / 2
        dy = A * (yr - yl) / 2
        vx = -dx - B * yr
        vy = dy + B * xl
        predicted_e += vx * vx + vy * vy
        predicted_p -= vx * dx + vy * dy
    q = pack([U] * n, [R] * n, *zip(*z))
    q, (e, j), (p, k), s = sample(csr, q)
    E, P, N = sum(e), sum(p), sum(s)
    require((E, P) == (predicted_e, predicted_p), "prelaunch")
    slack = E * E - P * P - B * B * E * N
    require(0 < N < F(1, 100) and slack > 0 and abs(P) <= A * E, "packet")
    speed = []
    seams = []
    for t in range(ticks):
        q, (e1, j1), (p1, k1), s1 = sample(csr, q)
        for before, after, flux in ((e, e1, j), (p, p1, k)):
            require(
                all(after[i] - before[i] == flux[i - 1] - flux[i] for i in range(n)),
                "continuity",
            )
        require((sum(e1), sum(p1), sum(s1), sum(j)) == (E, P, N, P), "totals")
        require(moment(e1) - moment(e) + n * j[-1] == P, "transport")
        speed.append(str((moment(s1) - moment(s)) / N))
        seams.append(str(j[-1]))
        e, j, p, k, s = e1, j1, p1, k1, s1
    return {
        "E": str(E),
        "P": str(P),
        "N": str(N),
        "slack": str(slack),
        "v": str(P / E),
        "norm_velocity": speed,
        "seam": seams,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 37
    csr, _ = build(n)
    rng = np.random.default_rng(7310)
    logs = []
    for i in range(5):
        z = [(F(0), F(0))] * n
        if i == 0:
            z[18] = (F(1, 20), F(0))
        else:
            z[15:22] = [
                (F(int(x), 256), F(int(y), 256)) for x, y in rng.integers(-5, 6, (7, 2))
            ]
        original = test(csr, z, 10)
        reverse = test(csr, [(y, -x) for x, y in reversed(z)], 10)
        require(
            F(original["P"]) == -F(reverse["P"]) and reverse["E"] == original["E"],
            "mirror",
        )
        require(
            all(q == "0" for q in original["seam"])
            and len(set(original["norm_velocity"])) > 1,
            "counterexample",
        )
        logs.append({"original": original, "reverse": reverse})
    seam = test(csr, z[18:] + z[:18], 10)
    require(
        seam["v"] == original["v"] and any(F(v) for v in seam["seam"]), "seam control"
    )
    print(logs[0], flush=True)
    write("rail_current", {"csr": csr.csr_sha256, "logs": logs, "seam": seam})


if __name__ == "__main__":
    run()
