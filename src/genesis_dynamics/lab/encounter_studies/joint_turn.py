"""All links fire together. Sign corners refer to the free output whole vectors."""

import itertools

import numpy as np

from .gap_mode import C, T, require, rule, transport, wave, write
from .gap_recoil import materialize
from .rail_current import F, flow_pair

J = np.arange(-48, 48)
SIGNS = list(itertools.product((1, -1), repeat=2))


def current(a):
    exact = np.array([[F(float(v)) for v in channel] for channel in a], dtype=object)
    (e, _), (p, _), n = flow_pair(exact, transport(exact))
    return np.array([sum(e), sum(p), sum(n)], dtype=object)


def launch(z):
    x, y = z
    a = np.stack((np.roll(0.6 * x + 0.8 * y, -1), np.roll(-0.8 * x + 0.6 * y, 1)))
    require(abs(transport(a) - z).max() < 1e-15, "inverse")
    one = np.ones(len(x))
    v = materialize((0.14 * one, 0.135 * one, 0 * one, a, np.zeros_like(a)))
    return a, v


def trial(st, z, mode):
    x, y = z
    a, v = launch(z)
    h = np.maximum(
        0,
        16 * 0.14**2 * (a * a).sum(0) / (float(C) + 32 * (1.2 * 0.14 - float(T)) ** 2)
        - float(T),
    )
    if mode == "emit":
        h *= 0
    th = -2 * np.arctan(h) if mode != "turn" else h * 0
    out = np.stack((np.cos(th) * x - np.sin(th) * y, np.sin(th) * x + np.cos(th) * y))
    refs = []
    signals = []
    for t in range(19):
        require(v[:, :22].min() > 0, "active")
        refs.append(v[:, [0, 1, 8, 9, 22]].copy())
        w = wave(v[:, :8])
        b = wave(v[:, 8:16])
        if t == 0:
            require(abs(w - a).max() < 1e-14 and not b.any(), "A0")
            start = current(w)
        if t == 1:
            require(abs(b - z).max() < 1e-14 and abs(v[:, 22] - h).max() < 1e-14, "B1")
        if t == 2:
            require(abs(w - out).max() < 1e-14 and abs(b).max() < 1e-14, "A2")
            delta = np.asarray(current(w) - start, float)
        signals.append(w if t % 2 == 0 else b)
        v = st.step(v.ravel()).reshape(v.shape)
    return delta, np.array(refs), np.array(signals), th


def first(x):
    hits = np.flatnonzero(abs(x).reshape(len(x), -1).max(1) > 1e-12)
    return int(hits[0]) if len(hits) else None


def run():
    rows = []
    for mode in ("base", "turn", "emit"):
        _, st = rule(len(J), mode)
        for axis, uneven, i in itertools.product((0, 1), (False, True), (-2, 0)):
            z = np.zeros((2, len(J)))
            z[0, abs(J) <= 3] = 0.1
            if axis:
                z[:, (abs(J) <= 2) & (J % 2 == 0)] = np.array([[0], [0.1]])
            if uneven:
                z[0, J == -3] = 0.15
            corners = []
            for s, t in SIGNS:
                target = z.copy()
                target[:, J == i] *= s
                target[:, J == i + 2] *= t
                corners.append(trial(st, target, mode))
            change, refs, signals, theta = map(np.array, zip(*corners))
            diff = np.array([1, -1, -1, 1]) @ change / 4
            angles = theta[0, (abs(J) <= 2) & (J % 2 == 0)]
            link_angles = theta[0, [48 + i, 50 + i]]
            energy = 0.0018 * (1 - np.cos(link_angles[0] - link_angles[1]))
            require(abs(energy - diff[0]) < 1e-14, "angle contrast")
            angle = angles[-1]
            pred = (
                (-1) ** axis
                * 0.01
                * (0.18 * (1 - np.cos(2 * angle)) - 0.24 * np.sin(2 * angle))
            )
            # Only compare equal turns with the supplied formula.
            if not uneven or i == 0 or mode != "base":
                require(
                    abs(diff[0]) < 1e-14 and abs(diff[1] - pred) < 1e-14, "equal turns"
                )
            else:
                require(abs(diff[0]) > 1e-12, "unequal")
            require(abs(change[:, 2]).max() < 1e-14, "power")
            require(abs(refs[:, :3] - refs[0, :3]).max() < 1e-14, "record")
            times = []
            for j, k in ((0, 1), (0, 2), (1, 3), (2, 3), (0, 3), (1, 2)):
                dp = (signals[j] ** 2 - signals[k] ** 2).sum(1)
                times.append(
                    {
                        "pair": [j, k],
                        "h": first(refs[j, :, :, 4] - refs[k, :, :, 4]),
                        "power": first(dp),
                        "a_power": first(dp * (np.arange(len(dp)) % 2 == 0)[:, None]),
                    }
                )
            rows.append(
                {
                    "mode": mode,
                    "axis": axis,
                    "uneven": uneven,
                    "link": [i, i + 2],
                    "h1": refs[0, 1, [46, 48, 50], 4].tolist(),
                    "angles": angles.tolist(),
                    "changes": change.tolist(),
                    "contrast": diff.tolist(),
                    "times": times,
                    "ref_error": float(abs(refs[:, :3] - refs[0, :3]).max()),
                    "h_through6": float(
                        abs(refs[:, :7, :, 4] - refs[0, :7, :, 4]).max()
                    ),
                }
            )
            print(
                mode, axis, uneven, i, diff[:2], [(q["power"], q["h"]) for q in times]
            )
    write(
        "joint_turn",
        {"rows": rows, "order": SIGNS, "threshold": 1e-12, "last_tick": 18},
    )


if __name__ == "__main__":
    run()
