"""Finite matrix diagnostic for the free velocity. No native update."""

import numpy as np


def exclusion(
    a, sites, width, change, outside, *, lossless, common_time, tolerance=0.0
):
    """Necessary defect floor in one consistent norm. Sites are on a ring."""
    if not (
        isinstance(width, int)
        and isinstance(sites, int)
        and 0 < width <= sites
        and 0 <= a <= 1
        and 0 <= outside <= change
        and tolerance >= 0
        and np.isfinite([a, change, outside, tolerance]).all()
    ):
        raise ValueError("invalid support or norm data")
    n = (width + 1) // 2
    clear = all(min(d % sites, (-d) % sites) >= width for d in (2 * n, 4 * n))
    if not lossless or not common_time or not clear or a in (0, 1):
        return {"status": "missing", "clear": clear}
    floor = a * (1 - a * a) * max(0, change - 4 * outside) / (8 * n * n)
    return {
        "status": "exclude" if floor > tolerance else "unresolved",
        "floor": floor,
        "clear": clear,
    }


def apply(z, a, kind="velocity"):
    """Real 2-rail arrays with sites on the penultimate axis."""
    b = np.sqrt(1 - a * a)

    def avg(x):
        return (np.roll(x, 1, -2) + np.roll(x, -1, -2)) / 2

    grad = a * (np.roll(z, -1, -2) - np.roll(z, 1, -2)) / 2
    x = np.roll(grad[..., 0], 1, -1)
    y = np.roll(grad[..., 1], -1, -1)
    p = np.stack((a * x - b * y, b * x + a * y), axis=-1) - a * avg(grad)
    if kind == "filter":
        return p + a * (z - a * a * avg(avg(z)))
    # Even-shift Helmholtz inverse, exact Fourier multiplier on this ring.
    denom = 1 - a * a * np.cos(2 * np.pi * np.fft.fftfreq(z.shape[-2])) ** 2
    return np.fft.ifft(np.fft.fft(p, axis=-2) / denom[:, None], axis=-2).real


def measure(U, a, width, *, origin=0, common_time=True, atol=1e-11):
    U = np.asarray(U)
    if (
        U.ndim != 2
        or U.shape[0] != U.shape[1]
        or len(U) % 2
        or not np.isfinite(U).all()
    ):
        raise ValueError("square two-component scattering matrix required")
    sites = len(U) // 2
    I = np.eye(len(U))
    change = U - I
    lossless = np.linalg.norm(U.conj().T @ U - I, ord=2) < atol
    far = change[((np.arange(len(U)) // 2 - origin) % sites) >= width]
    if a == 1:
        return {k: {"status": "missing"} for k in ("operator", "HS")}
    V = apply(I.reshape(-1, sites, 2), a).reshape(I.shape).T
    if not np.allclose(V, V.T, atol=atol, rtol=0):
        raise ValueError("current")
    defect = U.conj().T @ V @ U - V
    out = {}
    for key, order in (("operator", 2), ("HS", "fro")):

        def norm(q, order=order):
            return float(np.linalg.norm(q, ord=order)) if q.size else 0.0

        d, e, r = map(norm, (change, far, defect))
        result = exclusion(
            a,
            sites,
            width,
            d,
            min(e, d),
            lossless=lossless,
            common_time=common_time,
            tolerance=atol,
        )
        out[key] = dict(change=d, outside=e, defect=r, **result)
    return out
