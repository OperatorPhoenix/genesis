"""Pinned sign-port predictions, field-only restoration, guard and wider replay."""

from itertools import combinations

import numpy as np

from .fabric_freeze import ROOT, pinned
from .joint_turn import current
from .plane import write
from .sign_port import EVEN, OUT, J, cases, launch, require, rule, wave

PIN = "0c4d09f786e826ebd7a15363c0fc2ee4bea70ecf22ce29df741ed36316b40b00"
PANEL = "ff082ed0d69582f9f312e0aac84d3ebf9f784cf05be377c1d00578aa9f3f6ef0"
ODD = (abs(J) <= 13) & (J % 2 == 1)
WRITER = (abs(J) <= 12) & (J % 2 == 0)


def evolve(st, v, last):
    frames = [v.copy()]
    for _ in range(last):
        frames.append(st.step(frames[-1].ravel()).reshape(v.shape))
    f = np.array(frames)
    require(f[:, :, :22].min() > 0, "rails")
    return f


def play(st, v, h):
    q = v.copy()
    mid = len(v) // 2
    q[mid - 8 : mid + 9 : 2, 22] = h
    return evolve(st, q, 3)


def power(v):
    return (wave(v[:, :8]) ** 2).sum(0)


def spread(x):
    d = [float(abs(a - b).max()) for a, b in combinations(x, 2)]
    return [min(d), max(d)]


def run():
    f = pinned(ROOT / "work/geodesic_correspondence/edgehistory/forecast.json", PIN)
    require(f["panel"] == PANEL, "panel")
    inputs = pinned(OUT / "sign_port_inputs.json", PANEL)["rows"]
    pred = {r["id"]: r for r in f["rows"]}
    require(len(inputs) == len(pred) == len(f["rows"]) == 16, "coverage")
    _, st = rule(96, "base")
    _, big = rule(160, "base")
    rows = []
    summary = {}
    dark = evolve(st, launch(np.zeros((2, 96)))[1], 10)
    for family in ("flat", "ramp"):
        group = [x for x in cases() if x[1] == family]
        starts = {k: evolve(st, launch(z)[1], 10) for k, _, _, z in group}
        plus = next(starts[k] for k, _, s, _ in group if min(s) == 1)
        ref = plus[7, EVEN, 22]
        stats = []
        for key, _, signs, z in group:
            base = starts[key]
            h = base[7, EVEN, 22]
            require(
                {"id": key, "family": family, "h": h.tolist()} in inputs, "blind replay"
            )
            restored = play(st, base[7], ref)
            wide = evolve(big, np.pad(base[0], ((32, 32), (0, 0)), mode="edge"), 10)
            wide_rest = play(big, wide[7], ref)
            halo = max(
                abs(base - wide[:, 32:-32]).max(),
                abs(restored - wide_rest[:, 32:-32]).max(),
            )
            guard = abs(J) >= 16
            guard_diff = max(
                abs((base - dark)[:, guard]).max(),
                abs((restored - dark[7:])[:, guard]).max(),
            )
            require(halo < 1e-12, "wide")
            ep = np.array(
                current(wave(base[2, :, :8])) - current(wave(base[0, :, :8])), float
            )[:2]
            p = power(base[-1])
            q = power(restored[-1])
            obs = {
                "signs": signs,
                "bonds": signs[:-1] * signs[1:],
                "EP": ep,
                "odd": p[ODD],
                "restored": q[ODD],
                "even": p[WRITER],
                "even_restored": q[WRITER],
            }
            score = {}
            require(pred[key]["family"] == family, "family")
            for name, x in obs.items():
                label = "even" if name == "even_restored" else name
                y = np.asarray(pred[key][label])
                require(y.shape == x.shape and np.isfinite(y).all(), "forecast")
                err = abs(x - y)
                score[name] = {
                    "passed": int((err <= f["limits"][label]).sum()),
                    "total": x.size,
                    "worst": float(err.max()),
                }
            stats.append([h, p[ODD], q[ODD], p[WRITER]])
            rows.append(
                {
                    "id": key,
                    "family": family,
                    "score": score,
                    "truth": {k: v.tolist() for k, v in obs.items()},
                    "reader_gap": float(abs((p - q)[ODD]).max()),
                    "writer_gap": float(abs((p - q)[WRITER]).max()),
                    "restore_error": float(abs((q - power(plus[-1]))[ODD]).max()),
                    "guard": float(guard_diff),
                    "wide": float(halo),
                }
            )
        summary[family] = {
            name: spread(a)
            for name, a in zip(("h", "reader", "restore", "writer"), zip(*stats))
        }
        summary[family]["pre"] = float(
            max(abs(q[:7, :, 22] - plus[:7, :, 22]).max() for q in starts.values())
        )
        summary[family]["outside_h"] = float(
            max(
                abs(q[7, ~EVEN, 22] - plus[7, ~EVEN, 22]).max() for q in starts.values()
            )
        )
        for label, sl in (("guard", abs(J) == 16), ("beyond", abs(J) > 16)):
            diff = np.stack([(q - dark)[:, sl] for q in starts.values()])
            summary[family][label] = {
                "rails": float(abs(diff[:, :, :, :22]).max()),
                "field": float(abs(diff[:, :, :, 22]).max()),
                "words": float(np.ptp(diff, axis=0).max()),
                "wave": float(
                    max(
                        abs(wave(v[sl, i : i + 8])).max()
                        for q in starts.values()
                        for v in q
                        for i in (0, 8)
                    )
                ),
            }
        print(family, summary[family])
    for name in rows[0]["score"]:
        q = [r["score"][name] for r in rows]
        print(
            name,
            sum(r["passed"] for r in q),
            sum(r["total"] for r in q),
            max(r["worst"] for r in q),
        )
    for k in ("reader_gap", "writer_gap", "restore_error", "guard", "wide"):
        v = [r[k] for r in rows if min(r["truth"]["signs"]) < 0]
        print(k, min(v), max(v))
    write(
        "sign_score",
        {"rows": rows, "summary": summary, "forecast": PIN, "panel": PANEL},
    )


if __name__ == "__main__":
    run()
