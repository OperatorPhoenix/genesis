"""Score preregistered smooth phases and export source readings separately."""

import hashlib

import numpy as np

from .fabric_freeze import OUT, ROOT, pinned
from .gap_release import evolve, require, rule, start, wave, write


def run():
    where = ROOT / "work/geodesic_correspondence/gapmode"
    require(
        hashlib.sha256((where / "forecast.py").read_bytes()).hexdigest()
        == "f58f31ec690f0564b9463d274d23f02a55126242c8ebd9549c262310db192ad1",
        "forecast code",
    )
    forecast = pinned(
        where / "prediction.json",
        "14530448018f5df793bd18340c59cdd71bc0f354d85f5d3b7ff5fe18d23c937d",
    )
    spec = pinned(
        OUT / "gap_reserved.json",
        "54c9f24658d62f69b474eb4c2973116dba4c3300b7aa789f1567138a80337455",
    )
    n = spec["n"]
    j = np.arange(n) - n // 2
    csr, st = rule(n, "base")
    original = start(n)
    z = original[:, 4:8]
    traces = []
    rows = []
    for case, want in zip(spec["cases"], forecast["rows"], strict=True):
        require(case["id"] == want["id"], "id")
        angle = (
            case["amplitude"]
            * np.exp(-((j / case["width"]) ** 2))
            * np.cos(np.pi * j / case["period"])
        )
        v = original.copy()
        x, y = (z[:, 0] - z[:, 1]) / 2, (z[:, 2] - z[:, 3]) / 2
        rotated = (x + 1j * y) * np.exp(1j * angle)
        v[:, 4:8] = z.mean(1)[:, None] + np.stack(
            [rotated.real, -rotated.real, rotated.imag, -rotated.imag], axis=1
        )
        require(
            abs((wave(v[:, :8]) ** 2 - wave(original[:, :8]) ** 2).sum(0)).max()
            < 1e-14,
            "power",
        )
        trace = []
        result = evolve(st, v, spec["ticks"], trace)
        last = result["log"][-1]
        error = max(
            abs(np.array(last["flux"]) - want["net"]).max(),
            abs(last["best"] - want["peak"]),
        )
        require(
            len(trace) == 185
            and sum("8" in q for q in trace) == 93
            and sum("32" in q for q in trace) == 88,
            "readings",
        )
        traces.append({"id": case["id"], "trace": trace})
        rows.append({"id": case["id"], "max_error": float(error), "result": result})
        print(case["id"], error, last["flux"][-1], last["best"], flush=True)
    write("gap_readings", {"rows": traces})
    write("gap_blind", {"csr": csr.csr_sha256, "rows": rows})
    require(max(q["max_error"] for q in rows) < 1e-9, "prediction")


if __name__ == "__main__":
    run()
