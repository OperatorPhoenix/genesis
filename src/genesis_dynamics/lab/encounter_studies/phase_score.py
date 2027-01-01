"""Score each frozen scalar estimate against independent native sign interventions."""

import numpy as np

from .fabric_freeze import ROOT, pinned
from .phase_panel import OUT, inputs, movie, prepare, require
from .plane import write

FORECAST = "a9fa7e446f986a4fcfecb14d8ccd1b04f5f9d0f36b7372bd71c7bc3be17e0c93"
PANEL = "e3115b1026063978c478e8537750f07196815edccb30f49efb655830a08ef6dd"


def compare(truth, pairs):
    a = np.asarray(pairs, float)
    require(
        a.shape == (len(truth), 2) and np.isfinite(a).all() and (a[:, 1] >= 0).all(),
        "forecast shape",
    )
    err = abs(truth - a[:, 0])
    return {
        "forecast": pairs,
        "errors": err.tolist(),
        "fixed": (err <= 1e-8).tolist(),
        "conditional": (err <= a[:, 1]).tolist(),
    }


def run():
    f = pinned(ROOT / "work/geodesic_correspondence/readphase/audit.json", FORECAST)
    panel = pinned(OUT / "phase_inputs.json", PANEL)
    inputs()
    forecast = {q["id"]: q for q in f["rows"]}
    require(
        len(f["rows"]) == len(forecast) == 10
        and set(forecast) == {r["id"] for r in panel["rows"]},
        "identity",
    )
    rows = []
    for key, name, z, b, st in prepare():
        pred = forecast[key]
        d = movie(z, st, "site") - b
        require(
            max(
                abs(d[:4, 0]).max(),
                abs(d[:5, 2]).max(),
                abs(np.delete(d[4, 0], [30, 32, 34])).max(),
            )
            < 1e-12,
            "contrast",
        )
        truth = {
            "products": b[0, 5, 28:35:2] * b[0, 6, 30:37:2],
            "delta": d[4, 0, 30:35:2],
        }
        status = pred["status"]
        require(status in ("read", "rank"), "status")
        score = (
            {k: compare(v, pred[k]) for k, v in truth.items()}
            if status == "read"
            else {}
        )
        rows.append(
            {
                "id": key,
                "name": name,
                "status": status,
                "truth": {k: v.tolist() for k, v in truth.items()},
                "score": score,
            }
        )
        if not score:
            print(key, name, truth)
    summary = {}
    for target in ("products", "delta"):
        scores = [r["score"][target] for r in rows if r["score"]]
        e = np.concatenate([s["errors"] for s in scores])
        bounds = np.vstack([s["forecast"] for s in scores])[:, 1]
        summary[target] = {
            "total": len(e),
            "fixed": int(sum(e <= 1e-8)),
            "conditional": int(sum(e <= bounds)),
            "worst": float(e.max()),
            "bounds_over_tolerance": int(sum(bounds > 1e-8)),
        }
    print(summary)
    write(
        "phase_score",
        {"panel": PANEL, "forecast": FORECAST, "summary": summary, "rows": rows},
    )


if __name__ == "__main__":
    run()
