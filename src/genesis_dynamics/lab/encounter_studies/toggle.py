"""Identical state perturbation and delayed inverse. Tick 900 is logged before and after."""

import numpy as np

from .switch import require, templates, write


def main():
    i, tick, high, moving, rest = templates()
    impulse = np.array([0.35, 1.45])
    logs = []
    for name, init, T in [("roundtrip", moving, 1200), ("start", rest, 300)]:
        z = init.copy()
        z[i : i + 2, 3] -= impulse
        prev = init[i, :2]
        anchors = []
        powers = []
        det = []
        errors = {}
        pulses = []
        for t in range(T + 1):
            if t == 900:
                require(high(z).tolist() == [i, i + 1], "hold")
                errors[900] = float(abs(z + rest).max())
                z[i : i + 2, 3] += impulse
            q = high(z)
            require(abs(z).max() <= 1 and len(q) == 2 and q[1] == q[0] + 1, "core")
            p = z[q[0], :2]
            anchors.append(int(q[0]))
            powers.append(float((z[q] ** 2).sum(1).min()))
            if t:
                det.append(float(prev[1] * p[0] - prev[0] * p[1]))
            if t in (0, 900):
                pulses.append(z[i : i + 2, 3].tolist())
            if t == 300:
                errors[t] = float(
                    abs(z + (rest if T == 1200 else np.roll(moving, 60, axis=0))).max()
                )
            if t == 1200:
                errors[t] = float(abs(z - np.roll(moving, 60, axis=0)).max())
            prev = p
            if t < T:
                z = tick(z)
        print(
            name, errors, min(det), min(powers), max(abs(np.diff(anchors))), anchors[-1]
        )
        require(min(det) > 0 and max(abs(np.diff(anchors))) <= 1, "continuity")
        logs.append(
            {
                "name": name,
                "errors": errors,
                "anchors": anchors,
                "powers": powers,
                "det": det,
                "pulses": pulses,
            }
        )
    write("toggle", logs)


if __name__ == "__main__":
    main()
