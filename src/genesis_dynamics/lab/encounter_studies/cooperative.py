"""Two local emissions and a separate timing reader at fixed class powers."""

import hashlib
import json

import numpy as np

from .cold_screen import classes
from .gap_mode import ROOT, C, T, encode, fixed, pack, require, rule, wave

OUT = ROOT / "work/geodesic_lab/natural"


def run():
    n = 64
    mid = n // 2
    csr, step = rule(n, "base")
    u, r, v, b = fixed(0)
    tau = float(T)
    den = float(C) + 32 * u * u
    rho = np.sqrt(tau * den / (16 * r * r))
    s = rho / 2
    require(5.25 * rho**2 < 4e-5, "small launch")
    raw = {}
    rows = []
    for l, rgt in [(-1, 1), (-1, 17), (-17, 1), (-17, 17)]:
        x, y = np.zeros((2, n))
        x[[mid + l, mid + rgt]] = np.sqrt(2.5) * rho
        y[mid - 1] = s
        ones = np.ones(n)
        z = pack(
            encode(u * ones, r * ones, r * x, 0 * x),
            encode(v * ones, b * ones, b * y, 0 * y),
            0 * ones,
        )
        history = [z.copy()]
        for _ in range(4):
            history.append(step.step(history[-1].ravel().copy()).reshape(n, 23).copy())
        a = np.stack(history)
        raw[f"L{-l}_R{rgt}"] = a
        require(a[:, :, :22].min() > 0 and not a[:, [0, -1], 22].any(), "guard")
        budgets = []
        for t, state in enumerate(a):
            ax, ay = wave(state[:, :8])
            bx, by = wave(state[:, 8:16])
            budgets.append(classes(ax + 1j * ay, bx + 1j * by, t))
        budgets = np.array(budgets)
        require(abs(budgets - classes(x, y, 0)).max() < 1e-16, "class stocks")
        both = l == -1 and rgt == 1
        h = tau * (3 / (den + 3 * tau) - 1) if both else 0.0
        target = s * (0.6 + 0.8j) * (1 - 1j * h) / (1 + 1j * h)
        expected = (target.real / s) ** 2
        observed = wave(a[3, :, :8])[:, mid]
        out = wave(a[4, :, 8:16])[:, mid + 1]
        power = float(out @ out / s**2)
        fires = [
            [int(t), int(j - mid), float(a[t, j, 22])]
            for t, j in np.argwhere(a[:, :, 22] > 0)
        ]
        rows.append(
            {
                "sites": [l, rgt],
                "budgets": budgets.tolist(),
                "fires": fires,
                "h2": a[2, mid, 22],
                "target_h2": h,
                "A3": observed.tolist(),
                "target_A3": [target.real, target.imag],
                "B4": out.tolist(),
                "ratio": power,
                "target_ratio": expected,
                "minrail": a[:, :, :22].min(),
                "h1_error": abs(a[1, [mid + l, mid + rgt], 22] - 1.5 * tau).max(),
            }
        )
    path = OUT / "cooperative.npz"
    np.savez(path, **raw)
    doc = {
        "csr": csr.csr_sha256,
        "raw_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "fixed": fixed(0).tolist(),
        "rho": rho,
        "total": 5.25 * rho**2,
        "rows": rows,
    }
    (OUT / "cooperative.json").write_text(json.dumps(doc, indent=2))
    print(doc["total"], doc["rho"], doc["raw_sha256"])
    for row in rows:
        print(
            row["sites"], row["ratio"], row["ratio"] - row["target_ratio"], row["fires"]
        )
        require(
            row["h1_error"] < 1e-15
            and abs(row["h2"] - row["target_h2"]) < 1e-15
            and (row["h2"] > 0) == (row["target_h2"] > 0),
            "field",
        )
        require(
            abs(np.subtract(row["A3"], row["target_A3"])).max() < 1e-14
            and abs(row["ratio"] - row["target_ratio"]) < 1e-11,
            "read",
        )


if __name__ == "__main__":
    run()
