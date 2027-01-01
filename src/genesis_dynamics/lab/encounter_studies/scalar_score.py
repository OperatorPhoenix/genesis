"""Forecast and evaluate previously held reset times. Earlier observations remain separate."""

import hashlib
import json
import runpy

import numpy as np

from .gap_mode import rule, source, wave
from .pair_removal import N, main, replay, require, write
from .plane import OUT, ROOT
from .scalar_hold import cases


def intervention(z, i, st):
    section = z[:, i - 16 : i + 16]
    from .gap_recoil import materialize
    from .pair_clocks import kick
    from .pair_removal import views

    def after(angle):
        v = materialize(kick(views(section), 16, angle))
        for _ in range(2):
            v = st.step(v.ravel()).reshape(v.shape)
        require(v[:, :22].min() > 0, "turn")
        return (wave(v[:, :8])[:, [15, 17]] ** 2).sum(0)

    baseline = after(0)
    delta = np.array([after(t) - baseline for t in (np.pi / 4, -np.pi / 4)])
    x, y = z[3:5, i]
    expected = (y * y - x * x) / 2 + np.array([-1, 1]) * x * y
    require(
        abs(delta.sum(1)).max() < 1e-13 and abs(delta[:, 1] - expected).max() < 1e-13,
        "neighbors",
    )
    return float(np.linalg.norm(delta[:, 1]) * np.sqrt(2))


def run(march, fn):
    script = ROOT / "work/geodesic_correspondence/returntest/audit.py"
    require(
        hashlib.sha256(script.read_bytes()).hexdigest()
        == "c84dc2f17fd52214dae6b3454dc38414ac77b1f15214d2fc97f71c8c4b8d4b28",
        "freeze",
    )
    forecast = runpy.run_path(str(script))["forecast"]
    values = json.loads((OUT / "scalar_hold.json").read_text())
    predictions = {name: forecast(p) for name, p in values.items()}
    write("scalar_predictions", predictions)
    _, st = rule(32, "base")
    rows = []
    for name, side, z in cases(march):
        pred = predictions[name]
        i = N // 2 + side
        p = float(np.sum(z[3:5, i] ** 2))
        measured = intervention(z, i, st)
        require(p == pred["p"] and abs(measured - p) < 1e-13, "p")
        distance = float(abs((source()[:, :, 2:] ** 2).sum(2) - p).min())
        require((distance > 1e-4) == pred["below100"], "label")
        x = np.pad(z, ((0, 0), (1024, 1024)), mode="edge")
        rec = replay(march, x, side)
        gain = [row[1] for row in rec["trace"]]
        peak, end = max(gain), gain[-1]
        hits = [(v < 100) == pred["below100"] for v in (peak, end)]
        print(name, pred["below100"], peak, end, hits, flush=True)
        rows.append(
            dict(
                name=name,
                pred=pred,
                measured=measured,
                peak=peak,
                end=end,
                hits=hits,
                **rec,
            )
        )
        write("scalar_score", {"rows": rows})


if __name__ == "__main__":
    main(run)
