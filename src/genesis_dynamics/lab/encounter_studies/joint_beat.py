"""Carrier-only emission from opposite parity launches, reduced 8x2x2 section."""

import numpy as np

from .audit import write
from .stock_filter import require

x, y, z = np.indices((8, 2, 2)).reshape(3, -1)
idx = np.arange(32).reshape(8, 2, 2)
P = (
    2 * np.eye(32)
    + sum(np.eye(32)[np.roll(idx, s, j).ravel()] for j in range(3) for s in (-1, 1))
) / 8
A = (-1.0) ** y * (z == 0) * ((x == 0) * 1.0 + (x == 4))
B = (-1.0) ** y * (z == 0) * ((x == 1) * 1.0 - (x == 5))
R = 1


def leading(t):
    p, u = np.linalg.eigh(P)

    def project(val, v):
        basis = u[:, abs(p - val) < 1e-9]
        return basis @ (basis.T @ v)

    levels = np.unique(p.round(12))
    levels = [np.mean(p[abs(p - f) < 1e-9]) for f in levels]
    bands = []
    for v in levels:
        a = project(v, A + B)
        if np.linalg.norm(a) > 1e-8:
            bands.append((v / 2, np.arccos(v / 2), a / np.sqrt(1 - (v / 2) ** 2)))
    modes = {}

    def add(k, c, s):
        key = round(float(k), 12)
        q = modes.setdefault(key, [float(k), 0.0, 0.0])
        q[1] += c
        q[2] += s

    for c, w, a in bands:
        for d, l, b in bands:
            for v in levels:
                # The source is odd under four x steps. Remove the forbidden DC
                # before division, since individual ordered pairs may include DC.
                if abs(v - 1) < 1e-10:
                    continue
                m = d * project(v, a * b)[R]
                if abs(m) < 1e-12:
                    continue
                om = np.arccos(v)
                for delta, sign in ((w - l, 1), (w + l, -1)):
                    beat = np.arccos(np.clip(np.cos(delta), -1, 1))
                    val = m * sign / (2 * (np.cos(beat) - v))
                    add(beat, val, 0)
                    add(om, -val, -m * sign / (2 * np.sin(om)))
    coeff = [q for q in sorted(modes.values()) if np.linalg.norm(q[1:]) > 1e-10]
    return coeff, sum(
        c * np.cos((t + 1) * k) + s * np.sin((t + 1) * k) for k, c, s in coeff
    )


def main():
    t = np.arange(16385)
    coeff, ref = leading(t)
    print(coeff[:5])
    cases = [
        (h, name, s)
        for h in (512, 1024, 2048)
        for name, s in (
            ("both", A + B),
            ("minus", A - B),
            ("A", A),
            ("B", B),
            ("quarter", A + 1j * B),
            ("blank", 0 * A),
        )
    ]
    h = np.array([k for k, _, _ in cases])
    w = np.array([q for _, _, q in cases]) / h[:, None]
    require(np.all(w[:, R] == 0), "blank receiver")
    lag = np.zeros_like(w)
    f = g = np.zeros_like(w.real)
    records = []
    # Independent leading recurrence
    u = A + B
    old = np.zeros(32)
    a = b = np.zeros(32)
    err = 0.0
    peak = 0.0
    for j in t:
        records.append(f[:, R] * h * h)
        err = max(err, abs(ref[j] - a[R]))
        pu = P @ u
        a, b = 2 * (P @ a) - b + u * pu, a
        u, old = pu - old, u
        pw = w @ P
        v = (f + f @ P + (w.conj() * pw).real / 2) / (1 - abs(w) ** 2)
        peak = max(peak, np.max(abs(v)), np.max(abs(w)), np.max(abs(f)))
        w, lag = pw + 2 * v * w - lag, w
        f, g = 2 * (v - f) - g, f
    print(err, peak)
    require(err < 1e-8 and peak < 0.1, "modal replay and section range")
    data = []
    for (H, name, _), trace in zip(cases, np.array(records).T, strict=True):
        sign = {"both": 1, "minus": -1}.get(name, 0)
        r = 1 / H
        den = 128 * (1 - r * r) * (1 - r * r / 16)
        require(abs(trace[2] - sign * (10 - r * r) / den) < 1e-14, "second step")
        fit = np.column_stack([np.cos((t + 1) * q[0]) for q in coeff])
        weights = np.linalg.lstsq(fit, trace, rcond=None)[0]
        diff = np.max(abs(trace - sign * ref))
        if not sign:
            require(diff < 1e-9, "null")
        print(H, name, diff, weights[:2])
        data.append(
            {
                "H": H,
                "case": name,
                "first": trace[:12].tolist(),
                "last": trace[-1],
                "max_error": diff,
                "cosine_fit": weights.tolist(),
                "rejected_second": sign * 10 / den,
            }
        )
    write(
        "joint_beat",
        {
            "rows": data,
            "max_sign_residual": [
                float(
                    np.max(abs(np.array(records)[:, i] + np.array(records)[:, i + 1]))
                )
                for i in (0, 6, 12)
            ],
            "rejected_dc_scout": "Dividing ordered pairs before removing the cancelled DC gave spurious .00084201524 residual.",
            "coeff": coeff,
            "peak": peak,
            "linear_error": err,
            "scope": "Reduced cell, n=0..16384. Scaled F at initially blank (0,0,1), harmonics [angle,cosine,sine] at n+1, simultaneous least squares with predicted cosine frequencies. No blind identification. Rejected second value omitted numerator correction.",
        },
    )


if __name__ == "__main__":
    main()
