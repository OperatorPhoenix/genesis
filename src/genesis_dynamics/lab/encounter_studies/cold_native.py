"""Selected native follow-through. Inputs are specified by the independent cold screen."""

import json

import numpy as np

from .cold_screen import classes, fixed, prepare
from .gap_mode import encode, pack, rule, wave
from .plane import OUT, require, write


def trial(st, seed, steps):
    n = 768
    j = np.arange(n) - n // 2
    u, r, v, s = fixed(0)
    a, b = prepare(seed, n)
    init = classes(a, b, 0)
    total = init.sum()
    ones = np.ones(n)
    state = pack(
        encode(u * ones, r * ones, r * a.real, r * a.imag),
        encode(v * ones, s * ones, s * b.real, s * b.imag),
        0 * ones,
    )
    guard = 1.0
    prev = []
    logs = []
    drift = 0.0
    exported = np.zeros(2)
    for t in range(steps + 1):
        guard = min(guard, float(state[:, :22].min()))
        if guard <= 0:
            break
        qa, qb = [wave(state[:, i : i + 8]) for i in (0, 8)]
        a, b = qa[0] + 1j * qa[1], qb[0] + 1j * qb[1]
        p = (abs(a) ** 2 + abs(b) ** 2) / total
        drift = max(drift, float(abs(classes(a, b, t) - init).max()))
        box = np.convolve(p, np.ones(17), "valid")
        i = box.argmax() + 8
        if t >= 2:
            c, d = prev.pop(0)
            cross = (a * np.conj(c) + b * np.conj(d)).imag / total
        else:
            cross = 0 * p
        prev.append((a, b))
        if t % 2 == 0:
            logs.append(
                [
                    t,
                    float(p[abs(j) <= 8].sum()),
                    float(box.max()),
                    int(j[i]),
                    float(p @ j),
                    float(cross[abs(j) <= 8].sum()),
                    float(cross[i - 8 : i + 9].sum()),
                    float(state[:, 22].max()),
                    *exported.tolist(),
                    float(max(abs(a).max(), abs(b).max())),
                ]
            )
        if t < steps:
            flux = (qa[0] ** 2 - np.roll(qa[1] ** 2, -1)) / total
            exported += np.array([-flux[n // 2 - 9], flux[n // 2 + 8]])
            state = st.step(state.ravel()).reshape(state.shape)
    return {"minrail": guard, "stop": t, "class_error": drift, "log": logs}


def run():
    seeds = json.loads((OUT / "cold_screen.json").read_text())["rows"]
    rows = []
    for cut, key in [("base", "negative"), ("positive", "positive"), ("turn", "free")]:
        csr, st = rule(768, cut)
        for i in (
            [83, 115, 114, 51, 54, 14, 42, 82, 81, 50]
            if cut == "base"
            else [83, 115, 114, 51]
        ):
            rec = trial(st, seeds[i], 352)
            obs = seeds[i][key]
            if obs["guard"] < 0:
                log = np.array(rec["log"])
                require(
                    rec["stop"] >= 176
                    and abs(log[:89:4, 1:3] - np.array(obs["log"])[:, :2]).max() < 1e-9,
                    "screen parity",
                )
            print(
                key, i, rec["stop"], rec["class_error"], rec["log"][-1][:8], flush=True
            )
            rows.append({"id": i, "mode": key, "csr": csr.csr_sha256, "result": rec})
    write("cold_native", {"rows": rows})


if __name__ == "__main__":
    run()
