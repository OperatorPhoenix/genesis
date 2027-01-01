"""Normalized signal transport only. Initial-only perturbations of the same candidate."""

import numpy as np

from .gap_mode import expected, fixed, require, rule, source, wave, write


def start(n):
    bank = np.zeros((8, n, 4))
    bank[:, :, 0] = fixed(0)[1]
    bank[:, n // 2 - 64 : n // 2 + 64] = source()
    return expected(bank, 0)


def evolve(st, v, ticks=240, trace=None):
    n = len(v)
    mid = n // 2
    positions = np.arange(n) - mid
    radii = np.array([8, 32, 64])
    ix = np.column_stack((mid - radii - 1, mid + radii))
    flux = np.zeros((3, 2))
    logs = []
    error = 0.0
    guard = 1.0
    prev = None
    for t in range(ticks + 1):
        guard = min(guard, float(v[:, :22].min()))
        x, y = wave(v[:, :8])
        if trace is not None and t <= 184:
            line = {"t": t}
            for radius in (8, 32):
                if t % 2 == 0 and t <= (184 if radius == 8 else 174):
                    line[str(radius)] = [float(x[mid + radius]), float(y[mid - radius])]
            for site in (-8, 8):
                a = v[mid + site]
                line[f"ref{site:+d}"] = [float(a[22]), float((a[0] - a[1]) / 2)]
            trace.append(line)
        p = x * x + y * y + (wave(v[:, 8:16]) ** 2).sum(0)
        j = x * x - np.roll(y * y, -1)
        if t == 0:
            total = p.sum()
            initial = p.copy()
            ref = np.stack([initial[positions < -r].sum() for r in radii])
            far = np.stack([initial[positions > r].sum() for r in radii])
        else:
            error = max(error, float(abs(p - prev).max()), float(abs(p.sum() - total)))
        if t in (0, 16, 32, 64, 96, 128, 160, 192, 208, 240, ticks):
            window = np.convolve(p, np.ones(17), "valid")
            side = np.array(
                [
                    [p[positions < -r].sum() - l, p[positions > r].sum() - d]
                    for r, l, d in zip(radii, ref, far)
                ]
            )
            error = max(error, float(abs(side - flux).max()))
            logs.append(
                {
                    "t": t,
                    "flux": (flux / total).tolist(),
                    "best": float(window.max() / total),
                    "anchor": int(window.argmax() + 8 - mid),
                    "center": float(p[mid - 8 : mid + 9].sum() / total),
                    "mean": float(p @ positions / total),
                }
            )
        if t < ticks:
            flux += j[ix] * [-1, 1]
            prev = p + np.roll(j, 1) - j
            v = st.step(v.ravel()).reshape(v.shape)
    require(error < 1e-11 and guard > 0, "continuity")
    return {"error": error, "guard": guard, "total": float(total), "log": logs}


def run():
    n = 640
    csr, st = rule(n, "base")
    original = start(n)
    j = np.arange(n) - n // 2
    x, y = wave(original[:, :8])
    rows = {}
    for mode in (
        "base",
        "both_alt",
        "x_alt",
        "y_alt",
        "x_even",
        "x_all",
        "y_all",
        "signed",
        "quarter",
        "opposite",
        "single",
        "phase0",
        "pair",
        "triple",
        "symmetric",
        "alternating_pairs",
    ):
        v = original.copy()
        odd = j % 2 == 1
        if mode == "phase0":
            odd = np.zeros(n, bool)
            odd[64:576] = np.random.default_rng(0).integers(2, size=512)
        if mode in ("quarter", "opposite"):
            sign = np.where(odd, 1, -1) * (1 if mode == "quarter" else -1)
            v[:, 4:8] = np.where(
                sign[:, None] > 0, v[:, [7, 6, 4, 5]], v[:, [6, 7, 5, 4]]
            )
        else:
            for k, which in [(4, "x"), (6, "y")]:
                flip = np.zeros(n, bool)
                if mode in ("both_alt", "phase0", which + "_alt"):
                    flip = odd
                if mode == which + "_all":
                    flip = abs(j) <= 64
                if mode == "x_even" and k == 4:
                    flip = ~odd
                if mode == "signed":
                    flip = odd if k == 4 else ~odd
                if mode == "single":
                    flip = j == 0
                if mode == "pair":
                    flip = (j == 0) | (j == -1)
                if mode == "triple":
                    flip = abs(j) <= 1
                if mode == "symmetric":
                    flip = abs(j) == 1
                if mode == "alternating_pairs":
                    flip = (j % 4 == 1) | (j % 4 == 2)
                v[flip, k : k + 2] = v[flip, k : k + 2][:, ::-1]
        require(
            abs((wave(v[:, :8]) ** 2).sum(0) - x * x - y * y).max() < 1e-15
            and np.array_equal(v[:, 8:], original[:, 8:]),
            "matching",
        )
        rows[mode] = evolve(st, v)
        print(mode, rows[mode]["log"][-1], flush=True)
    write("gap_release", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    run()
