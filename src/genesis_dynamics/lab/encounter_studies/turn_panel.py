"""Change only native edge signs. Test both incident tips before overlap."""

from itertools import product

import numpy as np

from .two_bank import OUT, compile_rows, encode, native_rows, pack, require, wave, write


def wiring(n, f, w, turn):
    rows = native_rows(n)
    linear = f @ np.array([[0, -turn], [turn, 0]])
    for j in range(n):
        for dst in (4, 5, 6, 7):
            lane = dst // 2 - 2
            polarity = (-1) ** dst
            row = rows[23 * j + dst]
            for i, (_, m, ids) in enumerate(row):
                k = ids[0] % 23 - 8
                if k in (4, 5, 6, 7, 10, 11, 12, 13):
                    col = ((k - 4) % 6) // 2
                    mat = (f, linear, -f)[len(ids) - 1]
                    row[i] = (int(polarity * (-1) ** k * mat[lane, col]), m, ids)
            for offset in (8, 14):
                row = rows[23 * j + offset + dst]
                for i in range(16, 32):
                    _, m, ids = row[i]
                    val = w[lane, (i - 16) // 8]
                    bit = int(np.sign(val)) if m == 6 or abs(val) == 8 else 0
                    row[i] = (polarity * bit * (1, -1, -1, 1)[i % 4], m, ids)
    return rows


def launch(mask, n):
    u = np.full(n, 0.15)
    r = np.full(n, 0.125)
    z = np.zeros(n)
    x, y = z.copy(), z.copy()
    x[16] = 0.0225 * (mask & 1)
    y[32] = 0.0225 * (mask >> 1)
    return pack(encode(u, r, x, y), encode(u, r, z, z), z)


def panel():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 48
    require(
        wiring(n, np.eye(2, dtype=int), np.array([[6, -8], [8, 6]]), 1)
        == native_rows(n),
        "default signs",
    )
    logs = []
    for turn, df, dw, a, side in product((-1, 1), (-1, 1), (-1, 1), (6, 8), (-1, 1)):
        b = side * (14 - a)
        f = np.diag([1, df]) if dw == 1 else np.array([[0, -df], [1, 0]])
        w = f.T @ np.array([[a, -df * dw * b], [b, df * dw * a]])
        t = f @ w
        pred = int(np.sign(df * turn * t[0, 0] * t[1, 0]))
        csr, step = compile_rows(wiring(n, f, w, turn))
        worlds = [launch(i, n) for i in range(4)]
        for _ in range(13):
            worlds = [step.step(v.ravel()).reshape(v.shape) for v in worlds]
            require(
                all(v.min() >= 0 and v[:, :22].min() > 0 for v in worlds),
                "positive rails",
            )
        z, l, r, p = [wave(v[:, 8:16]) for v in worlds]
        require(
            not np.any(
                (np.linalg.norm(l, axis=0) > 1e-12)
                & (np.linalg.norm(r, axis=0) > 1e-12)
            ),
            "overlap",
        )
        delta = (p**2 - (l + r - z) ** 2).sum(axis=0)
        loss = -delta[[23, 25]]
        outer = delta[[21, 27]]
        ok = bool(min(np.r_[loss, outer] * pred) > 1e-12)
        logs.append(
            {
                "turn": turn,
                "f": f.tolist(),
                "w": w.tolist(),
                "prediction": pred,
                "loss": loss.tolist(),
                "outer": outer.tolist(),
                "ok": ok,
                "csr": csr.csr_sha256,
            }
        )
        print(turn, df, dw, a, pred, loss, outer, ok)
    require(
        len({row["csr"] for row in logs}) == 32
        and sum(row["prediction"] for row in logs) == 0,
        "balanced",
    )
    write("turn_panel", {"rows": logs})
    require(all(row["ok"] for row in logs), "prediction")


if __name__ == "__main__":
    panel()
