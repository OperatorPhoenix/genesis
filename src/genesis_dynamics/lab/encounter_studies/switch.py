"""Prepared single-tick start and stop interventions on 3210."""

import numpy as np

from .slow import OUT, build, m, require, write


def templates():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 384
    i = 64
    _, st = build(n)

    def tick(z):
        return st.step(z.ravel()).reshape(n, 4)

    def high(z):
        return np.flatnonzero((z * z).sum(1) > 1)

    moving = m.seed(24, n, n // 2 - 114)
    rest = m.seed(0, n, n // 2)
    for _ in range(403):
        moving = tick(moving)
    for _ in range(1200):
        rest = tick(rest)

    def align(z):
        return np.roll(z, i - high(z)[0], axis=0)

    moving, rest = map(align, (moving, rest))
    return i, tick, high, moving, rest


def main():
    i, tick, high, moving, rest = templates()
    rows = []
    for mode in ("stop", "start", "free", "rest"):
        z = (moving if mode in ("stop", "free") else rest).copy()
        if mode == "stop":
            z[i + 1, 3] = -0.75
        if mode == "start":
            z[i : i + 2, 3] = [0.95, -0.98]
        xs = []
        powers = []
        det = []
        prev = None
        for t in range(301):
            sites = high(z)
            require(len(sites) == 2 and sites[1] == sites[0] + 1, "pair")
            x = int(sites[0])
            xs.append(x)
            powers.append(float((z[sites] ** 2).sum(1).min()))
            p = z[x, :2]
            if t:
                det.append(float(prev[1] * p[0] - prev[0] * p[1]))
            prev = p
            if t < 300:
                z = tick(z)
        target = np.roll(moving, 60, axis=0) if mode in ("start", "free") else rest
        err = abs(z - (-1 if mode in ("start", "stop") else 1) * target).max()
        require(
            min(det) > 0 and max(abs(np.diff(xs))) <= 1 and err < 2e-6,
            "rotation and target",
        )
        later = None
        if mode == "stop":
            for _ in range(300):
                z = tick(z)
            later = abs(z + rest).max()
            print("stop600", later)
        print(mode, min(powers), min(det), err, xs[-1])
        rows.append(
            {
                "mode": mode,
                "powers": powers,
                "det": det,
                "anchors": xs,
                "error": err,
                "stop600": later,
            }
        )
    write("switch", rows)


if __name__ == "__main__":
    main()
