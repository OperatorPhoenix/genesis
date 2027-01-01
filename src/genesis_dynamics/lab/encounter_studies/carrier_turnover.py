"""Reduced parity recurrence and independent modal check, without native time claims."""

from types import FunctionType

import numpy as np

from .wavework import energy, require, section, write


def trial(a, h):
    shape = (4, 4, 4)
    step = FunctionType(section.__code__, dict(section.__globals__, SH=shape))
    x, y, z = np.indices(shape)
    mask = (-1.0) ** y * (x == 0) * (z % 2 == 0)
    start = mask[..., None] * [a, 0, 0, 0, h, 0]
    state = start.copy()
    shift = np.roll(start, 2, 0)
    norm2 = 8 * (a * a + h * h)
    best = {}
    peak = scalar = 0.0
    for n in range(1, 4097):
        state = step(state)[-1]
        totals = energy(state)
        scalar = max(scalar, np.max(abs(state[..., 2])))
        peak = max(
            peak, abs(totals["total"] - norm2), abs(totals["charge"] + 8 * a * h)
        )
        distances = [
            np.sqrt(np.sum((state - target) ** 2) / norm2) for target in (start, shift)
        ]
        q = state[..., 3] * state[..., 1] - state[..., 4] * state[..., 0]
        for key, value in (
            ("return", distances[0]),
            ("translation", distances[1]),
            ("origin", np.sqrt(np.sum(state[0] ** 2) / norm2)),
        ):
            if key in best and value >= best[key]["value"]:
                continue
            best[key] = {
                "n": n,
                "value": value,
                "distances": distances,
                "q_by_x": q.sum((1, 2)),
                "slot_fraction": (state**2).sum((1, 2, 3)) / norm2,
                "max_origin": np.max(abs(state[0])),
            }
    require(peak < 1e-12 and scalar < 1e-12, "reduced recurrence")
    # Compare both lags with the independent Fourier recurrence.
    b = (
        np.array([1, 0, -1, 0])[:, None, None] + np.array([1, 0, -1, 0])[None, None, :]
    ) / 8
    theta = np.arccos(b)
    w = np.fft.fftn(mask)
    for row in best.values():
        n = row["n"]

        def mode(j, w=w, theta=theta):
            return np.fft.ifftn(
                w
                * (a * np.sin((j + 1) * theta) - 1j * h * np.sin(j * theta))
                / np.sin(theta)
            )

        v, u = mode(n), mode(n - 1)
        predicted = np.stack((v.real, v.imag, 0 * x, u.real, u.imag, 0 * x), -1)
        delta = max(
            abs(np.sqrt(np.sum((predicted - t) ** 2) / norm2) - d)
            for t, d in zip((start, shift), row["distances"], strict=True)
        )
        require(delta < 1e-10, "modal distances")
        row["modal_error"] = delta
        row["slot_fraction"] = row["slot_fraction"].tolist()
        row["q_by_x"] = row["q_by_x"].tolist()
    print(a, h, scalar, peak, [(k, r["n"], r["value"]) for k, r in best.items()])
    return {"a": a, "h": h, "scalar": scalar, "peak": peak, "best": best}


def main():
    rows = [trial(0.006, h) for h in (0.008, -0.008, 0.0)]
    write(
        "carrier_turnover",
        {
            "scope": "Reduced sections 1..4096 on 4 cubed. Distances relative to initial two-slot norm. Origin is the full x=0 plane.",
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
