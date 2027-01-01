"""Blind native transfer and post-freeze ablation of measured boundary data only."""

import hashlib
import runpy

from .active_port import OLD, OUT, panel, require
from .outcomes import dual
from .two_port_score import LIMIT, ROOT, measure, pinned, write

PANEL = "32359dc42170251f9b704418a0a5cab8bfbd1a1f5b6b4a3edda16ba6c346bc00"
FREEZE = "289529cc539fe609d447bd6bd4a5ca5eddb23eff7aded036f082aabd2c5d1838"
SCRIPT = "794a64361881ac0f0285c85223f3f1f98c88cd8bf0e21f3d17626471190ae6ee"
D = ROOT / "work/geodesic_correspondence/activeport"


def run():
    base = pinned(OUT / "active_port_inputs.json", PANEL)["rows"]
    forecast = pinned(D / "audit.json", FREEZE)
    pred = {r["id"]: r for r in forecast["rows"]}
    require(
        len(pred) == len(base) == len(forecast["rows"]) == 8
        and forecast["sha"] == PANEL,
        "coverage",
    )
    script = D / "audit.py"
    require(hashlib.sha256(script.read_bytes()).hexdigest() == SCRIPT, "null code")
    calc = runpy.run_path(str(script))["calc"]
    rows = []
    for src, (row, name, a, checks) in zip(base, panel(), strict=True):
        require(src == row, "same observations")
        key = row["id"]
        scope = "development" if key in OLD else "blind"
        results = {}
        for kind, overrides in [
            ("full", {}),
            ("zero_h", {"h": [0.0] * 163}),
            ("fixed_r", {"r": [row["r"][0]] * 163}),
        ]:
            f = pred[key] if not overrides else calc(dict(row, **overrides))
            truth, score, signs = measure(a, f)
            results[kind] = {"score": score, "signs": signs}
            print(
                key,
                scope,
                kind,
                [(v["passed"], "{:.3g}".format(v["worst"])) for v in score.values()],
                flush=True,
            )
        report = dual(
            "frozen transfer at active port",
            results["full"],
            survivors={"launch": name, "checks": checks},
            collective={k: results[k] for k in ("zero_h", "fixed_r")},
            exports={k: v.tolist() for k, v in truth.items()},
            returns="not tested",
            unresolved=[
                "finite 80 walks",
                "one common sign per time parity",
                "ablations retrospective, native dynamics unchanged",
            ],
        )
        rows.append(dict(id=key, scope=scope, **report))
    write(
        "active_score",
        {
            "rows": rows,
            "limits": LIMIT,
            "panel": PANEL,
            "freeze": FREEZE,
            "script": SCRIPT,
        },
    )


if __name__ == "__main__":
    run()
