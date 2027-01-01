"""One flash, two sign-controlled arms. Native measurements vs conditional exact walk."""

import numpy as np

from .flash import T, r, radius, s
from .joint_turn import (
    SIGNS,
    F,
    current,
    materialize,
    require,
    rule,
    transport,
    wave,
    write,
)
from .rail_current import flow_pair

M = 120
A, B, P = F(3, 5), F(4, 5), F(1, 2)
H = T * (F(51, 50) ** 2 - 1)
CO, SI = (1 - H * H) / (1 + H * H), -2 * H / (1 + H * H)
WEIGHTS = np.array([1, -1, -1, 1]) / 4


def inverse(z):
    x, y = z
    return np.stack((np.roll(A * x + B * y, -1), np.roll(-B * x + A * y, 1)))


def arms(n):
    z = np.full((2, 2, 2 * M), F(0), object)
    z[0, 1, M - n] = z[1, 0, M + 2 + n] = P
    for _ in range(n):
        z = np.stack([inverse(q) for q in z])
    return z


def initial(z):
    q = z.copy()
    q[:, M] = np.array([[CO, SI], [-SI, CO]]) @ q[:, M]
    return inverse(q)


def direct(q):
    h, p, n = flow_pair(q, transport(q))
    return np.array([sum(h[0]), sum(p[0]), sum(n)], object)


def ordinary(a):
    v = transport(a) - 0.3 * (np.roll(a, 1, axis=1) + np.roll(a, -1, axis=1))
    g = 0.3 * (np.roll(a, -1, axis=1) - np.roll(a, 1, axis=1))
    return np.array([(v * v).sum(), -(v * g).sum()])


def exact(n, pair):
    # Trigger belongs to disjoint moving parity. Assume the only field event is H.
    delta = []
    for l, d in SIGNS:
        z = l * pair[0] + d * pair[1]
        a = initial(z)
        require(not a[:, ::2].any(), "probe parity")
        delta.append(direct(z) - direct(a))
    mixed = (delta[0] - delta[1] - delta[2] + delta[3]) / 4
    ep = F(9, 50) * SI * P**2 * A ** (2 * n)
    late = 2 * A * B**3 * P**2 * A ** (2 * n + 2)
    require(mixed[0] == mixed[1] == ep and mixed[2] == 0, "EP")
    for w in range(2 * n + 5):
        contrast = 2 * (pair[0] * pair[1]).sum(axis=0)
        if w < 2 * n + 4:
            require(not contrast.any(), "early power")
        else:
            require(contrast[M + 2] == late and contrast[M] == -late, "reveal")
        pair = np.stack([transport(q) for q in pair])
    return ep, late


def native(st, n, z, cut):
    alpha = initial(z).astype(float)
    alpha[:, M] = 1.02 * np.array([3.0, -1.0]) / np.sqrt(10.0)
    one = np.ones(2 * M)
    state = materialize(
        (r * one, s * one, 0 * one, radius * alpha, np.zeros_like(alpha))
    )
    hist = []
    event = 0
    for t in range(4 * n + 13):
        require(state[:, :22].min() > 0, "positive")
        h = state[:, 22]
        if t == 1:
            event = h[M]
            require(abs(event - float(H)) < 1e-14 and np.count_nonzero(h) == 1, "flash")
        else:
            require(not h.any(), "extra event")
        a = wave(state[:, 8:16] if t % 2 else state[:, :8]) / radius
        hist.append((a * a).sum(0))
        if t == 0:
            before = current(a)
            raw = ordinary(a)
        if t == 2:
            diff = np.asarray(current(a) - before, float)
            change = ordinary(a) - raw
            if not cut:
                require(
                    abs(a[:, ::2] - z.astype(float)[:, ::2]).max() < 1e-11, "landing"
                )
        state = st.step(state.ravel()).reshape(state.shape)
    return diff, np.array(hist), event, change


def run():
    steps = {k: rule(2 * M, k)[1] for k in ("base", "turn")}
    rows = []
    for n in (0, 1, 2, 4, 6, 8, 12, 16):
        pair = arms(n)
        ep, late = exact(n, pair)
        record = {
            "n": n,
            "ep": float(ep),
            "late": float(late),
            "ratio": str(ep / late),
            "ep_exact": str(ep),
            "late_exact": str(late),
            "B_tick": 4 * n + 9,
            "A_tick": 4 * n + 10,
            "only_field_tick": 1,
            "last_tick": 4 * n + 12,
        }
        for mode, st in steps.items():
            out = [
                native(st, n, l * pair[0] + d * pair[1], mode == "turn")
                for l, d in SIGNS
            ]
            delta, hist, event, raw = map(np.array, zip(*out))
            target = 4 * n + 10
            power = np.tensordot(WEIGHTS, hist, axes=1)
            spread = np.ptp(hist, axis=0).max(axis=1)
            observed = WEIGHTS @ delta
            hits = np.flatnonzero(spread > 1e-11)
            record[mode] = {
                "raw_mixed": (WEIGHTS @ raw).tolist(),
                "changes": delta.tolist(),
                "mixed": observed.tolist(),
                "h1": event.tolist(),
                "first": int(hits[0]) if hits.size else None,
                "pre": float(spread[: target - 1].max()),
                "B": float(spread[target - 1]),
                "A": power[target, [M, M + 2]].tolist(),
            }
        print(
            n,
            record["ep"],
            record["base"]["mixed"][:2],
            record["turn"]["mixed"][:2],
            record["base"]["first"],
            record["late"],
            record["base"]["A"],
            flush=True,
        )
        require(
            record["base"]["first"] == 4 * n + 9
            and abs(record["base"]["A"][1] - float(late)) < 1e-11
            and abs(record["base"]["A"][0] + float(late)) < 1e-11,
            "reveal",
        )
        rows.append(record)
    require(len({r["ratio"] for r in rows}) == 1, "constant ratio")
    write(
        "latent_turn",
        {
            "rows": rows,
            "signs": SIGNS,
            "threshold": 1e-11,
            "threshold_units": str(radius),
            "flash_exact": str(H),
        },
    )


if __name__ == "__main__":
    run()
