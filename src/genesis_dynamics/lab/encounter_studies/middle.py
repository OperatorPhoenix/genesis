"""Head-on 3210 encounter with matched central transfer controls."""

import json

import numpy as np

from ..kernel import ROOT
from .slow import OUT, build, m, require, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    ref = json.loads(
        (ROOT / "work/geodesic_fabric/slow/encounter/exact.json").read_text()
    )
    n = 384
    _, st = build(n)

    def tick(z):
        return st.step(z.ravel()).reshape(n, 4)

    a = n // 2 - 14

    def high(z):
        return (np.flatnonzero((z * z).sum(1) > 1) - a).tolist()

    z = m.seed(24, n, a - 114)
    for _ in range(400):
        z = tick(z)
    phases = [np.roll(z, 34, axis=0)]
    for _ in range(4):
        phases.append(tick(phases[-1]))
    checks = []
    for row in ref:
        p, d, s = row["p"], row["d"], row["s"]
        l = phases[0]
        r = s * np.roll(phases[p][::-1], d - 27, axis=0)
        u = l + r
        events = []
        for t in range(301):
            if not u.any():
                break
            if t == 46 and (p, d, s) == (0, 27, -1):
                joint = u.copy()
                left = l.copy()
                right = r.copy()
            events.append(high(u))
            u = tick(u)
            if t < 46:
                l = tick(l)
                r = tick(r)
        checks.append(
            [
                p,
                d,
                s,
                events[: len(row["events"])] == row["events"],
                t,
                row.get("death"),
            ]
        )
    require(
        len(checks) == 20
        and all(ok and t == (death or 300) for _, _, _, ok, t, death in checks),
        "cases",
    )
    region = slice(a + 13, a + 15)
    require(high(joint) == [8, 9, 13, 14, 18, 19], "contact")
    scaled = left + right
    scaled[region] *= np.linalg.norm(
        joint[region], axis=1, keepdims=True
    ) / np.linalg.norm(scaled[region], axis=1, keepdims=True)
    require(abs(scaled).max() <= 1, "range")
    logs = {}
    for name, base, donor in [
        ("free", left, left),
        ("full", joint, joint),
        ("transfer", left, joint),
        ("linear", left, left + right),
        ("matched", left, scaled),
        ("alone", left * 0, joint),
        ("cut", joint, left * 0),
    ]:
        z = base.copy()
        z[region] = donor[region]
        stages = {}
        for t in range(201):
            if not z.any():
                break
            if t in [0, 1, 5, 50, 100, 150, 200]:
                stages[t] = high(z)
            z = tick(z)
        logs[name] = {
            "power": (donor[region] ** 2).sum(1).tolist(),
            "dead": t if not z.any() else None,
            "high": stages,
        }
        print(name, logs[name])
    require(
        [logs[k]["dead"] for k in ("full", "transfer", "linear", "alone", "cut")]
        == [56, 55, None, 48, 60],
        "transfer",
    )
    write("middle", {"checks": checks, "logs": logs})


if __name__ == "__main__":
    main()
