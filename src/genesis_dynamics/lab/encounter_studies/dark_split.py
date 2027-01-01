"""First phase-dependent field term using polarized incident power on a native clock."""

import numpy as np

from .dark_force import c, raw, require, rule, start, tau, write
from .gap_recoil import transport, turn


def run():
    n = 256
    o = n // 2
    _, st = rule(n, "base")

    def step(v):
        q = st.step(v.ravel()).reshape(v.shape)
        require(q[:, :22].min() > 0, "rails")
        return q

    v = start(n)
    clock = [v]
    for _ in range(64):
        clock.append(step(clock[-1]))
    rows = []
    for d in (22, 26, 30):
        left = np.zeros((2, n))
        right = left.copy()
        left[0, o - d] = right[1, o + d] = 1
        eps = 1e-4
        worlds = []
        for sign in (1, -1):
            q = v.copy()
            for i in (12, 18):
                q[o - d, i : i + 2] += raw(v)[1][o - d] * eps * np.array([1, -1])
                q[o + d, i + 2 : i + 4] += (
                    raw(v)[1][o + d] * eps * sign * np.array([1, -1])
                )
            worlds.append(q)
        prev = 0.0
        end = 2 * d + 4
        for t in range(1, end + 1):
            worlds = [step(q) for q in worlds]
            if t % 2:
                r, _, h, _, _ = raw(clock[t])
                # In the first shared row the incoming components are orthogonal.
                # Their outgoing norm cross term is exactly their incoming dot.
                if t == 1:
                    cross = np.zeros(n)
                else:
                    cross = np.roll(left[0] * right[0], 1) + np.roll(
                        left[1] * right[1], -1
                    )
                den = c + np.roll(h, 1) + np.roll(h, -1) + 32 * (1.2 * r - tau) ** 2
                mixed = 64 * r * r * cross / den * (clock[t + 1][:, 22] > 0)
                if t + 1 < end:
                    require(not mixed.any(), "earlier split")
                else:
                    require((np.flatnonzero(mixed) - o).tolist() == [-1, 1], "location")
                    result = mixed[[o - 1, o + 1]]
                if t > 1:
                    left, right = [
                        turn(transport(a), -clock[t - 1][:, 22]) for a in (left, right)
                    ]
            if t < end:
                prev = max(prev, abs(worlds[0][:, 22] - worlds[1][:, 22]).max())
        direct = (worlds[0][:, 22] - worlds[1][:, 22])[[o - 1, o + 1]]
        prediction = np.array([4.112155314e-10, -4.105429941e-10]) * 0.6 ** (
            2 * (d - 22)
        )
        require(np.allclose(result, prediction, rtol=1e-9, atol=0), "prediction")
        rows.append(
            {
                "distance": d,
                "t": end,
                "coefficient": result.tolist(),
                "eps": eps,
                "direct": direct.tolist(),
                "earlier_native_max": prev,
            }
        )
    print(rows)
    write("dark_split", {"rows": rows})


if __name__ == "__main__":
    run()
