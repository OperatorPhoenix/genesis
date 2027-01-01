"""Frozen 12-site beat test. Native autonomous histories including early fires."""

import hashlib
import json
from math import asin, cos, pi, sin, sqrt

import numpy as np

from .cold_screen import classes
from .gap_mode import ROOT, C, T, encode, fixed, pack, require, rule, wave

OUT = ROOT / "work/geodesic_lab/natural"


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/beatflash/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "5d588b1d4d57bb795d9941fc972ac9c83f70ecc0c8677af93dfbc799496ef4f8",
        "plan",
    )
    csr, step = rule(12, "base")
    u, r, v, b = fixed(0)
    tau = float(T)
    rho = sqrt(tau * (float(C) + 32 * u * u) / (16 * r * r))
    s = rho / 2
    e = 2e-6
    axis = (2 + 1j) / sqrt(5)
    c = -0.4 / (sqrt(0.91) + sqrt(0.75))
    delta = asin(0.3)
    ones = np.ones(12)
    rows = []
    raw = {}
    contrasts = []
    for n in (64, 176, 177):
        for i in (1, -1):
            for shifted in range(1 if n == 177 else 2):
                U = axis if i == 1 else 1j * axis
                z = np.zeros(12, complex)
                for j in range(12):
                    if (j + n) % 2:
                        z[j] = s * axis * (-1) ** ((j + n + 1) // 2)
                    else:
                        angle = i * pi * j / 6 + n * delta + shifted * pi / 6
                        z[j] = (
                            s
                            * sqrt(1 + e)
                            * (-1) ** ((i * j + n) // 2)
                            * (1 + cos(angle) - 1j * c * sin(angle))
                            * U
                        )
                state = pack(
                    encode(u * ones, r * ones, r * z.real, r * z.imag),
                    encode(v * ones, b * ones, 0 * ones, 0 * ones),
                    0 * ones,
                )
                history = [state.copy()]
                for _ in range(2 * n + 3):
                    history.append(
                        step.step(history[-1].ravel().copy()).reshape(12, 23).copy()
                    )
                a = np.stack(history)
                key = f"n{n}_i{i}_offset{shifted}"
                raw[key] = a
                require(a[:, :, :22].min() > 0, "rail")
                fires = [
                    [int(t), int(j), float(a[t, j, 22])]
                    for t, j in np.argwhere(a[:, :, 22] > 0)
                ]
                stocks = []
                for t, frame in enumerate(a):
                    x, y = wave(frame[:, :8])
                    p, q = wave(frame[:, 8:16])
                    stocks.append(classes(x + 1j * y, p + 1j * q, t))
                h = a[2 * n + 1, 0, 22]
                out = wave(a[-1, :, 8:16])[:, 1]
                ratio = float(out @ out / s**2)
                target = tau * e if not shifted else 0.0
                expected = (
                    0.8
                    * target
                    * (1 - 2 * target)
                    * (2 + target)
                    / (1 + target**2) ** 2
                )
                row = {
                    "id": key,
                    "stocks": np.asarray(stocks[0]).tolist(),
                    "stock_error": float(abs(np.asarray(stocks) - stocks[0]).max()),
                    "fires": fires,
                    "h": h,
                    "B": out.tolist(),
                    "ratio": ratio,
                    "minrail": a[:, :, :22].min(),
                }
                if n != 177:
                    row.update(
                        {
                            "expected_h": target,
                            "ideal_excess": expected,
                            "B_error": (ratio - 1) - expected,
                            "hit_match": [f[:2] for f in fires]
                            == ([] if shifted else [[2 * n + 1, 0]]),
                        }
                    )
                else:
                    row["preempted"] = bool(fires and fires[0][0] == 1)
                rows.append(row)
                print(key, fires, ratio - 1, row.get("B_error"))
            if n != 177:
                actual = rows[-2]["ratio"] - rows[-1]["ratio"]
                ideal = rows[-2]["ideal_excess"]
                contrasts.append(
                    {
                        "n": n,
                        "direction": i,
                        "difference": actual,
                        "ideal": ideal,
                        "relative_error": actual / ideal - 1,
                    }
                )
    path = OUT / "beatflash.npz"
    np.savez_compressed(path, **raw)
    doc = {
        "plan": pin,
        "csr": csr.csr_sha256,
        "rho": rho,
        "raw_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "rows": rows,
        "contrasts": contrasts,
    }
    (OUT / "beatflash.json").write_text(json.dumps(doc, indent=2))
    print(contrasts)


if __name__ == "__main__":
    run()
