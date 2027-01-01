"""Compare reduced raw-lag responses with the quartic slow generator."""

from math import cos, pi

import numpy as np

from .audit import OUT, write
from .fabric_freeze import pinned

PIN = "924c56dade48ac7b420f543212d9047a205f63b2633fd6af6859d91ca6458d62"


def gains(row, times):
    h = (
        (20 / 27) * row["g"] ** 2 * cos(2 * pi * row["phase_pi"])
        if row["p"] == 0.25
        else 0.0
    )
    # Carrier beat through the uniform scalar mode survives at zero scalar launch.
    h += 8 / 225
    m = np.array([[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [h, 0, 64 / 15, 0]])
    # Half-time propagator by scaling, series and squaring.
    e = z = np.eye(4)
    for k in range(1, 28):
        z = z @ m / (64 * k)
        e = e + z
    e = np.linalg.matrix_power(e, 32)
    # Initial derivative at fixed raw carrier lags is 4, not the fixed-action 64/15.
    state = np.array([[0.0, 0.0], [1.0, 0.0], [0.0, 1.0], [4.0, 0.0]])
    pred = []
    for t in times:
        state = e @ state
        pred.append(state[1].tolist())
    diff = np.array(row["records"])[:, 1:] - pred
    err = np.linalg.norm(diff, axis=1) / np.linalg.norm(pred, axis=1)
    return {
        "feedback": h,
        "prediction": pred,
        "observed_minus_predicted": diff.tolist(),
        "relative_norm_error": err.tolist(),
    }


def main():
    data = pinned(OUT / "resonant_cell.json", PIN)
    rows = [gains(r, data["times"]) for r in data["rows"]]
    for H in (128, 256, 512):
        for p in (0, 0.25, 0.75):
            err = np.array(
                [
                    g["relative_norm_error"]
                    for r, g in zip(data["rows"], rows, strict=True)
                    if r["H"] == H and r["p"] == p
                ]
            )
            print(H, p, err.max(), err[:, 3].max(), err[:, -1].max())
    write(
        "resonant_gain_full",
        {
            "source": PIN,
            "omission_control": "resonant_gain.json at 5833beaac omits +8/225 and is rejected.",
            "rows": rows,
            "scope": "Same order as resonant_cell. Predicted mean tangent pair from phi prime; phi fourth = 64/15 phi second + feedback phi. No parameter fit or asymptotic certification.",
        },
    )


if __name__ == "__main__":
    main()
