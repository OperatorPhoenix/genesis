"""Separate the 6144 failures by removal, total power, parity ratio and cut plane."""

import numpy as np

from .pair_removal import flat, kick, main, mix, powers, require, template, views, write

N = 14848
J = np.arange(N) - N // 2


def start(march, side, solo):
    q = flat(template(N, 2 if side else 0, side) if solo else mix(N, 24, 2))
    march(q, 6144)
    return q


def isolate(raw, side, cut, mode):
    nominal = flat(template(N, 2 if side else 0, side))
    q = raw.copy()
    if cut is None:
        return q
    q[:, J > cut if not side else J <= cut] = nominal[:, 0, None]
    original = powers(q)
    target = powers(nominal)
    if mode == "total":
        target = original * target.sum() / original.sum()
    if mode == "ratio":
        target = target * original.sum() / target.sum()
    if mode != "raw":
        for k, factor in enumerate(np.sqrt(target / original)):
            q[3:5, k::2] *= factor
        require(abs(powers(q) - target).max() < 1e-12, "reset")
    return q


def replay(march, q, side, signs):
    initial = powers(q)
    ix = N // 2 + side
    local = abs(J - side) <= 8
    turns = [flat(kick(views(q), ix, g * 1e-6)) for g in signs]
    norms = [np.linalg.norm(x - q) for x in turns]
    logs = []
    for t in range(0, 8193, 128):
        if t:
            march(q, 128)
            for z in turns:
                march(z, 128)
        a, b = q[3:5]
        p = a * a + b * b
        require(
            abs(initial - powers(q)).max() < 1e-9 and not q[2, [0, -1]].any(), "guard"
        )
        export = [float(p[(J < -16) | (J > 40)].sum())]
        for radius in (16, 48, 128):
            export.extend(
                [float(p[J < side - radius].sum()), float(p[J > side + radius].sum())]
            )
        logs.append(
            {
                "t": t,
                "power": float(p[local].sum()),
                "center": float((J[local] - side) @ p[local] / p[local].sum()),
                "angle": float(np.arctan2(b[ix], a[ix])),
                "export": export,
                "gains": [
                    float(np.linalg.norm(z - q) / n)
                    for z, n in zip(turns, norms, strict=True)
                ],
            }
        )
    return {
        "initial": initial.tolist(),
        "logs": logs,
        "slip": float(np.diff(np.unwrap([x["angle"] for x in logs])).sum()),
    }


def run(march, fn):
    base = start(march, 0, False)
    rows = []
    for side in (0, 24):
        solo = start(march, side, True)
        for parent, raw in (("pair", base), ("sham", solo)):
            for cut in (None, 10, 13):
                for mode in (
                    ("full",)
                    if cut is None
                    else ("raw", "reset", "total", "ratio")
                    if parent == "pair"
                    else ("raw", "reset")
                ):
                    q = isolate(raw, side, cut, mode)
                    record = replay(march, q, side, [])
                    print(
                        parent,
                        side,
                        cut,
                        mode,
                        record["slip"],
                        record["logs"][-1]["export"],
                        flush=True,
                    )
                    rows.append(
                        dict(parent=parent, side=side, cut=cut, mode=mode, **record)
                    )
                    write("late_export", {"rows": rows})


if __name__ == "__main__":
    main(run)
