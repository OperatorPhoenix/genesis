"""Single paths and their signed sums. Only the initial B bank is perturbed."""

import numpy as np

from .gap_probe import inject
from .gap_release import require, rule, start, wave, write

N = 384
M = N // 2
TICKS = 120


def trace(st, left, right):
    v = start(N)
    packet = np.zeros((2, N))
    packet[0, M - 1], packet[1, M + 1] = left, right
    inject(v, packet, 1.0)
    frames = []
    for t in range(1, TICKS + 1):
        v = st.step(v.ravel()).reshape(v.shape)
        require(v[:, :22].min() > 0, "active rails")
        a, b = wave(v[:, :8]), wave(v[:, 8:16])
        probe, src = (a, b) if t % 2 else (b, a)
        if t == 1:
            require(abs(probe - packet).max() < 1e-14, "launch")
        p = (probe**2).sum(0)
        require(abs(p.sum() - left**2 - right**2) < 1e-14, "power")
        frames.append(np.stack([v[:, 22], *src, (src**2).sum(0), p, *probe]))
    return np.stack(frames)


def compare(x, y):
    d = abs(x - y)
    series = np.stack(
        [
            d[:, 0].max(1),
            d[:, 1:3].max((1, 2)),
            d[:, 3].max(1),
            d[:, 4].max(1),
            d[:, 0, M - 1 : M + 2].max(1),
        ],
        axis=1,
    )
    first = [
        int(np.argmax(col > 1e-12)) + 1 if np.any(col > 1e-12) else None
        for col in series.T
    ]
    print(first, series[-1], flush=True)
    return {"first": first, "series": series.tolist(), "peaks": series.max(0).tolist()}


def run():
    csr, st = rule(N, "base")
    blank = trace(st, 0, 0)
    rows = []
    for e in (0.01, 0.005):
        l, r, p, m = [
            trace(st, a * e, b * e) for a, b in ((1, 0), (0, 1), (1, 1), (1, -1))
        ]
        markers = [
            (q[1, 0, M - 1 : M + 2] - blank[1, 0, M - 1 : M + 2]).tolist()
            for q in (l, r, p, m)
        ]
        h = float(p[1, 0, M])
        f = [float(q[4, 4, M + 1] / (2 * e**2)) for q in (p, m)]
        print(e, markers, h, f, flush=True)
        paths = compare(l, r)
        joint = compare(p, m)
        require(markers[0][0] > 0 and markers[1][2] > 0, "marker")
        require(all(abs(q[2, 4, M] / (2 * e**2) - 1) < 1e-11 for q in (p, m)), "gather")
        require(
            abs(h - 0.08142065256) < 1e-10
            and abs(f[0] - 0.00042371664) < 1e-10
            and abs(f[1] - 0.99957628336) < 1e-10,
            "ports",
        )
        require(
            joint["first"][0] == 6
            and joint["first"][3] == 4
            and joint["first"][1] == 8,
            "timing",
        )
        rows.append(
            {
                "eps": e,
                "markers": markers,
                "h": h,
                "fractions": f,
                "paths": paths,
                "joint": joint,
                "gather": [q[2, 5:, M].tolist() for q in (p, m)],
            }
        )
    write(
        "gap_paths",
        {
            "csr": csr.csr_sha256,
            "order": [
                "h",
                "source",
                "source power",
                "probe power",
                "h within one site",
            ],
            "rows": rows,
        },
    )


if __name__ == "__main__":
    run()
