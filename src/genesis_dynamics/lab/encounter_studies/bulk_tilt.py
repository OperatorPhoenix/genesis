"""Matched shifted and spectrally reweighted Gaussian starts in reduced wavework."""

import numpy as np
from scipy.optimize import brentq

from .bulk_flight import U, forecast, require, run, symbol, write


def spectrum(L):
    b = symbol(L)
    s = np.sqrt(1 - b * b)
    c = b - U
    t = np.sqrt(1 - c * c)
    weights = np.stack([(1 - b) / s, (1 + b) / s], -1)
    return t - s, c / t, weights


def precision(L, lam):
    e, g, w = spectrum(L)
    d = 1 + w * (e / 2 + lam * g)[..., None]
    require(d.min() > 0, "positive tilt")
    return d


def fit(L):
    e, g, w = spectrum(L)

    def force(lam):
        return np.mean((w / precision(L, lam)).sum(-1) * g)

    lam = brentq(force, 0.0, 1.0, xtol=1e-15)
    d = precision(L, lam)
    z = (w / d).sum(-1)
    velocity = -np.sqrt(2 * np.mean(z * e))
    normalizer = np.log(d).sum(-1).mean()
    carrier = np.mean((np.log(d) + 1 / d - 1).sum(-1))
    require(abs(normalizer - carrier - velocity**2 / 4) < 1e-13, "likelihood balance")
    return {
        "L": L,
        "lam": lam,
        "velocity": velocity,
        "rate": normalizer,
        "force": force(lam),
        "carrier": carrier,
        "scalar": velocity**2 / 4,
        "minimum": d.min(),
    }


def modes(x):
    a = x[..., :2]
    b = x[..., 3:5]
    return np.fft.fftn(
        np.stack([a + b, a - b], -1) / np.sqrt(2), axes=(0, 1, 2), norm="ortho"
    )


def prepare(x, d, velocity, tilt, shift):
    v = x.copy()
    if tilt:
        y = np.fft.ifftn(
            modes(x) / np.sqrt(d[..., None, :]), axes=(0, 1, 2), norm="ortho"
        )
        require(abs(y.imag).max() < 1e-12, "real lag pairs")
        v[..., :2] = (y.real[..., 0] + y.real[..., 1]) / np.sqrt(2)
        v[..., 3:5] = (y.real[..., 0] - y.real[..., 1]) / np.sqrt(2)
    if shift:
        v[..., 2] += velocity / 2
        v[..., 5] -= velocity / 2
    return v


def main():
    fits = [fit(L) for L in (16, 32)]
    print(fits, flush=True)
    p = fits[-1]
    rows = []
    for L in (6, 8, 10, 12):
        d = precision(L, p["lam"])
        velocity = p["velocity"]
        for seed in (48211, 48212):
            x = np.random.default_rng(seed).standard_normal((L, L, L, 6))
            for tilt, shift in (
                (False, False),
                (False, True),
                (True, False),
                (True, True),
            ):
                v = prepare(x, d, velocity, tilt, shift)
                llz = (
                    np.log(d).sum(-1).mean()
                    - 0.5 * np.sum((d[..., None, :] - 1) * abs(modes(v)) ** 2) / L**3
                )
                llf = velocity / 2 * (v[..., 2] - v[..., 5]).mean() - velocity**2 / 4
                own = llz * tilt + llf * shift
                direct = (
                    np.log(d).sum(-1).mean() * tilt + 0.5 * np.sum(v**2 - x**2) / L**3
                )
                require(abs(own - direct) < 1e-13, "likelihood by change of variables")
                start = v / L**3
                pred, _ = forecast(L, start)
                record = run(L, start)
                print(
                    L,
                    seed,
                    int(tilt),
                    int(shift),
                    round(float(record["tau"]), 5),
                    round(float(record["mean"]), 5),
                    round(float(llz + llf), 6),
                    flush=True,
                )
                rows.append(
                    {
                        "L": L,
                        "seed": seed,
                        "tilt": tilt,
                        "shift": shift,
                        "ll_carrier": llz,
                        "ll_scalar": llf,
                        "ll_full": llz + llf,
                        "ll_own": own,
                        "forecast": pred,
                        "record": record,
                    }
                )
    write(
        "bulk_tilt",
        {
            "scope": "Reduced finite matched Gaussian trials only. PCG64 iid standard slots, scale L^-3. Common continuum parameters from grid 32. Positive log ratios per site favor tilted over original density. No inferred asymptotic probability.",
            "fits": fits,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
