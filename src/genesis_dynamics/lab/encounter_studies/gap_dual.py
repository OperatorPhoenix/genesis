"""Relative sign at fixed power. Compare independent native runs, no interventions."""

import numpy as np

from .gap_probe import inject, pulse
from .gap_release import require, rule, start, wave, write


def run():
    n = 800
    csr, st = rule(n, "base")
    j = np.arange(n) - n // 2
    e = 0.0005
    left = pulse(j, 0)

    def right(phase):
        x, y = pulse(-j, phase)
        return np.stack([-y, x])

    def trace(packet):
        v = start(n)
        inject(v, packet, e)
        seq = []
        for t in range(1, 322):
            v = st.step(v.ravel()).reshape(v.shape)
            require(v[:, :22].min() > 0, "guard")
            a, b = wave(v[:, :8]), wave(v[:, 8:16])
            probe, src = (a, b) if t % 2 else (b, a)
            p = (probe**2).sum(0)
            s = (src**2).sum(0)
            require(abs(p.sum() / e**2 - (packet**2).sum()) < 1e-7, "power")
            seq.append(
                np.stack(
                    [
                        p,
                        v[:, 22],
                        (v[:, 0] - v[:, 1]) / 2,
                        (v[:, 8] - v[:, 9]) / 2,
                        s,
                        *src,
                        np.full(n, j @ s / s.sum()),
                    ]
                )
            )
        return np.stack(seq)

    out = {}
    for label, u, v in (
        ("alone", left, right(0)),
        ("same", left + right(0), left - right(0)),
        ("other", left + right(1), left - right(1)),
    ):
        d = (trace(u) - trace(v)) / e**2
        vals = abs(d).max(2)
        peak = vals.max(0)
        if label == "other":
            require(peak.max() < 1e-4, "class null")
        else:
            require(peak[1] > 1e-4 and peak[4] > 1e-4, "response")
        print(label, peak, d[-1, -1, 0], vals[-1], flush=True)
        out[label] = {
            "peak": peak.tolist(),
            "ticks": (vals.argmax(0) + 1).tolist(),
            "series": vals.tolist(),
            "center": d[:, -1, 0].tolist(),
        }
    write(
        "gap_dual",
        {
            "csr": csr.csr_sha256,
            "eps": e,
            "fields": [
                "probe power",
                "h",
                "rA",
                "rB",
                "source power",
                "source x",
                "source y",
                "source center",
            ],
            "rows": out,
        },
    )


if __name__ == "__main__":
    run()
