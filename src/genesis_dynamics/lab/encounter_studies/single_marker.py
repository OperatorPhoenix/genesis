"""One moving marker with no prepared field, and independent launch controls."""

import numpy as np

from .fabric_freeze import ROOT, pinned
from .mobile_marker import AMP, SH, TICKS, R, U, advance, build, read, require, write

ORIGINAL = "064b4fb0bcc6fd694ca9e97cfacd1ee374f9c8d1da598b930f7a213a0798d856"


def trial(step, starts):
    x = np.full((*SH, 38, 2), float(U))
    x[..., 34:, :] += float(R) * np.array([1, -1])
    p = np.zeros((*SH, 6))
    z = np.zeros((*SH, 28))
    for pos, phase, sign in starts:
        p[pos, 0, 0, phase] += sign
    x[..., 28:34, :] += AMP * p[..., None] * [1, -1]
    rows = []
    for t in range(TICKS + 1):
        wave = (x[..., 0] - x[..., 1]) / (2 * AMP)
        field, markers = wave[..., :28], wave[..., 28:34]
        charge = read(field)
        prediction = np.zeros(SH)
        expected = np.zeros_like(p)
        for pos, phase, sign in starts:
            dx, slot = divmod(t + phase, 6)
            j = (pos + dx) % SH[0]
            expected[j, 0, 0, slot] += sign
            prediction[j, 0, 0] += sign
            prediction[pos, 0, 0] -= sign
        qe = abs(charge - prediction).max()
        ze = abs(field - z).max()
        pe = abs(markers - expected).max()
        mean = abs(x.mean(-1) - float(U)).max()
        ref = abs(AMP * wave[..., 34:] - float(R)).max()
        require(
            max(qe, pe, ze) < 1e-10 and max(mean, ref) < 1e-12 and x.min() > 0, "replay"
        )
        rows.append(
            {
                "t": t,
                "q_error": qe,
                "field_error": ze,
                "marker_error": pe,
                "mean": mean,
                "ref": ref,
                "low": x.min(),
                "axis": charge[:, 0, 0].tolist(),
                "marker_axis": markers.sum(-1)[:, 0, 0].tolist(),
                "net": charge.sum(),
                "peak": abs(charge).max(),
                "field_stock": (field**2).sum(),
                "marker_stock": (markers**2).sum(),
            }
        )
        if t < TICKS:
            v, h, p = advance(z, p)
            z = v + h
            x = step.step(x.ravel()).reshape(x.shape)
    return rows


def main():
    old = pinned(ROOT / "work/geodesic_lab/natural/mobile_marker.json", ORIGINAL)
    step, data = build()
    require(old["sha"] == data["sha"], "same graph")
    starts = {
        "positive": [(0, 0, 1)],
        "negative": [(0, 0, -1)],
        "blank": [],
        "mixed": [(0, 0, 1), (2, 3, -0.5)],
    }
    runs = {name: trial(step, s) for name, s in starts.items()}
    for name, rows in runs.items():
        print(
            name,
            max(x["q_error"] for x in rows),
            max(x["field_error"] for x in rows),
            max(x["marker_error"] for x in rows),
            [x["t"] for x in rows if x["peak"] < 1e-10][:20],
        )
    for name in ("positive", "negative"):
        require(
            [r["t"] for r in runs[name] if r["peak"] < 1e-10]
            == [t for t in range(TICKS + 1) if t % 30 < 6],
            "overlap windows",
        )
    write(
        "single_marker",
        dict(
            **data,
            original=ORIGINAL,
            shape=SH,
            amp=AMP,
            starts=starts,
            runs=runs,
            scope="Periodic 5 cubed. Triples are x, phase and signed amplitude in units .001. All fields initially zero. Stock in amplitude squared units. Mean, ref and low raw.",
        ),
    )


if __name__ == "__main__":
    main()
