"""Signed words on the saved square. Phase i indexes initial stage i."""

import json
from hashlib import sha256

import numpy as np

from .audit import OUT
from .contender import circuit, peak
from .triggerport import contrast, require, write

PIN = "1239ce116c60e1b295c82b76418d27dc2b70ddc3b2747033dac38cbd9e0ae8a2"
WORDS = ("++++++++++", "+-+-+-+-+-", "-++++-++++", "-+++++++++")


def main():
    receipt = (OUT / "contender_fixed.json").read_bytes()
    require(sha256(receipt).hexdigest() == PIN, "equilibrium")
    ref = json.loads(receipt)
    path = OUT / ref["raw"]
    require(sha256(path.read_bytes()).hexdigest() == ref["sha256"], "arrays")
    with np.load(path) as arr:
        blank = arr["blank"]
        pos = arr["positive_phase_delta"]
        neg = arr["negative_phase_delta"]
        steady = arr["positive_full"]
        active = arr["mask"][..., None] == np.arange(6)
    require(
        peak(np.partition(np.maximum(abs(pos), abs(neg)), -2, axis=0)[-2]) == 0,
        "disjoint",
    )
    g = circuit()
    step, data = g.compile()
    require(data["sha"] == ref["sha"] and data["audit"]["passed"], "wire")
    idx = np.r_[g.banks[0] : g.h : 2, g.y + 1 : g.y + 18 : 3, g.turn : g.x[1, 4] : 2]

    def powers(raw):
        plus, minus = raw[..., idx], raw[..., idx + 1]
        return ((plus - minus) / 2) ** 2, plus**2 + minus**2

    sp, rp = powers(steady)
    hs = slice(g.h, g.h + 6)
    runs = []
    for word, period in zip(WORDS, (1, 2, 5, 10), strict=True):

        def assemble(pattern):
            return blank + np.stack(
                [(pos if s == "+" else neg)[j] for j, s in enumerate(pattern)]
            ).sum(0)

        start = assemble(word)
        raw = start
        frames = []
        for t in range(11):
            pattern = word[-t:] + word[:-t]
            s, r = powers(raw)
            h = raw[..., hs]
            currents = contrast(raw, g.gate, 12)[..., ::2][active]
            frames.append(
                {
                    "t": t,
                    "pattern": pattern,
                    "return_sup": peak(raw - start),
                    "prediction_sup": peak(raw - assemble(pattern)),
                    "contrast_power_sup": peak(s - sp),
                    "site_power_sup": peak(s.sum(-1) - sp.sum(-1)),
                    "raw_pair_power_sup": peak(r - rp),
                    "h_sup": peak(h - steady[..., hs]),
                    "active_h": h[active].tolist(),
                    "fires": np.count_nonzero(h),
                    "current": currents.tolist(),
                    "current_error": peak(
                        currents - (0.001 if pattern[8] == "+" else -0.001)
                    ),
                }
            )
            if t < 10:
                raw = step.step(raw.ravel()).reshape(raw.shape)
        first = next((a["t"] for a in frames[1:] if a["return_sup"] < 1e-13), None)
        runs.append(
            {"word": word, "expected": period, "first": first, "frames": frames}
        )
        print(word, first, max(a["prediction_sup"] for a in frames), flush=True)
    write(
        "contender_word",
        dict(
            **data,
            source=PIN,
            raw_pin=ref["sha256"],
            runs=runs,
            scope="Native periodic cube. Stage j at launch carries word[j], then word[(j-t) mod 10]. Return compares all raw coordinates to launch at 1e-13. Power and h against saved all-positive equilibrium. Four selected currents in lexicographic order at stage 8.",
        ),
    )
    verify(runs)


def verify(runs):
    for run in runs:
        require(run["first"] == run["expected"], "minimal return")
        for a in run["frames"]:
            require(
                (
                    a["return_sup"] < 1e-13
                    if a["t"] % run["expected"] == 0
                    else a["return_sup"] > 1e-13 and a["pattern"] != run["word"]
                ),
                "return gap",
            )
            require(
                a["fires"] == 4
                and max(
                    a[k]
                    for k in (
                        "prediction_sup",
                        "h_sup",
                        "contrast_power_sup",
                        "raw_pair_power_sup",
                        "site_power_sup",
                        "current_error",
                    )
                )
                < 1e-13,
                "reads",
            )


if __name__ == "__main__":
    main()
