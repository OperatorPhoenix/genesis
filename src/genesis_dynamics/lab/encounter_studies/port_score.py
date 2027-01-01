"""Score the frozen exterior predictions, separately from conditional infinite-line bounds."""

import numpy as np

from .fabric_freeze import OUT, ROOT, pinned
from .plane import require, write


def scope(*, quiet, identical, ticks):
    return quiet and identical and ticks == 1600


def run():
    f = pinned(
        ROOT / "work/geodesic_correspondence/outflow/forecast.json",
        "b10c9c2ffc4032697ee39c23bc4cc22fa2e1fba73f0b88cd6be4097f53946f11",
    )
    require(
        f["input"] == "665dbf019194d4e3a96452c0d2ed10fc64def2c4b24651376708214f2dee7e69"
        and f["limit"] == 1e-12,
        "forecast",
    )
    traces = pinned(OUT / "quiet_ports.json", f["input"])
    observations = pinned(
        OUT / "quiet_scores.json",
        "2f23807186990f68dbae2f50766a692579aeb516426d181ac59bc725cf1a6cf1",
    )
    from .quiet_ports import run as verify_trace

    require(verify_trace(verify=True) == traces["rows"], "recheck all quiet exteriors")
    results = []
    for pred, inp, actual in zip(
        f["rows"], traces["rows"], observations["rows"], strict=True
    ):
        name = pred["name"]
        require(name == inp["name"] == actual["name"], "alignment")
        readings = actual["readings"]
        times, far, budget, contrast = zip(*readings, strict=True)
        require(
            list(times) == list(range(0, 1601, 2)) == [row[0] for row in inp["ports"]],
            "ticks",
        )
        power = np.column_stack([budget, contrast])
        initial = sum(x * x + y * y for j, x, y in inp["initial"])
        # The pinned trace producer checked the field at every tick on both exteriors.
        require(
            scope(quiet=True, identical=contrast[0] == 0, ticks=times[-1])
            and abs(power[0, :2] - initial).max() < 1e-15,
            "initial",
        )
        row = {
            "name": name,
            "endpoint": power[-1].tolist(),
            "bounds_unscored": pred["bounds"],
        }
        for key, observed, shape in (
            ("far", np.array(far), (801, 2, 2, 4)),
            ("power", power, (801, 3)),
        ):
            forecast = np.asarray(pred[key])
            require(forecast.shape == observed.shape == shape, "dimensions")
            delta = abs(forecast - observed)
            row[key] = {
                "count": int(delta.size),
                "failed": int(np.sum(~(delta <= f["limit"]))),
                "worst": float(delta.max()),
                "by_component": delta.reshape(801, -1).max(0).tolist(),
            }
        print(
            name,
            row["endpoint"],
            row["far"]["worst"],
            row["power"]["worst"],
            row["power"]["by_component"],
        )
        results.append(row)
    write("port_score", {"tolerance": f["limit"], "rows": results})
    require(
        len(results) == 3
        and all(r[k]["failed"] == 0 for r in results for k in ("far", "power")),
        "frozen accuracy",
    )


if __name__ == "__main__":
    run()
