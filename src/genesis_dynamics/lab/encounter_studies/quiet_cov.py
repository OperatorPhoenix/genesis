"""Two planes, exact infinite quiet correlations and finite Gaussian sample price."""

from fractions import Fraction as F

import numpy as np

from .detector_arms import DIRS, EDGES, walk
from .flag_correlation import DIR, SITES, moment, require, write


def kernels(nmax):
    # C4 rotations and plane reflection generate the remaining columns.
    ports = np.vstack([SITES, SITES + [0, 0, 2]])
    polys = [[1], [0, 1]]
    while len(polys) <= nmax:
        polys.append(
            [
                2 * a - b
                for a, b in zip([0] + polys[-1], polys[-2] + [0, 0], strict=True)
            ]
        )
    free = []
    for n, poly in enumerate(polys):
        # The static pole cancels against the Chebyshev remainder.
        rem = [0] * (n % 2) + [-x for x in poly]
        rem[0] += 1
        for i in range(2, len(rem)):
            rem[i] += rem[i - 2]
        require(not any(rem[-2:]), "division")

        def avg(c, d):
            return sum(x * moment(j, tuple(d)) for j, x in enumerate(c) if x)

        row = []
        for i, site in enumerate(ports):
            d = -site
            a, b = DIR[0], DIR[i % 4]
            flat = avg(rem, d + a - b) - avg(rem, d + a) - avg(rem, d - b) + avg(rem, d)
            osc = avg(poly, d)
            if n % 2:
                osc = -osc - (avg(poly, d + a) if i % 4 == 2 else 0)
            elif i % 4 == 0:
                osc *= 2
            row.append(flat * F(1, 16) + osc * F(1, 2))
        blocks = [
            np.array([np.roll(row[j : j + 4], i) for i in range(4)], dtype=object)
            for j in [0, 4]
        ]
        A, B = blocks
        free.append(np.block([[A, B], [B, A]]))
    port = [np.eye(8, dtype=int).astype(object), np.full((8, 8), F())]
    for n in range(2, nmax + 1):
        col = -sum(
            free[n - 1 - i] @ (port[i][:, 0] + port[i + 1][:, 0]) for i in range(n - 1)
        )
        A, B = [
            np.array([np.roll(col[j : j + 4], i) for i in range(4)], dtype=object).T
            for j in [0, 4]
        ]
        port.append(np.block([[A, B], [B, A]]))
    return np.array(port)


def direct():
    sites = [tuple(x) for x in np.vstack([SITES, SITES + [0, 0, 2]])]
    p = np.eye(8)[0]
    out = [p]
    z = {}
    for _ in range(6):
        z = walk(z) if z else {}
        a = []
        for site, d, x in zip(sites, DIRS * 2, p, strict=True):
            v = z.get(site, np.zeros(28))
            a.append(v @ EDGES[d])
            z[site] = v + (x - a[-1]) * EDGES[d]
        p = -np.array(a)
        out.append(p)
    return np.array(out)


def price(K, n, empty):
    # One vertex per plane. Gaussian law exactly by covariance before common scaling.
    rows = K[:n, [0, 4], :]
    i = np.arange(n)
    lag = i[:, None] - i
    R = rows[np.abs(lag)][:, :, :, [0, 4]]
    R = np.where((lag >= 0)[:, :, None, None], R, R.swapaxes(2, 3))
    if empty:
        R -= np.einsum("tij,skj->tsik", rows, rows)
    cov = R.transpose(2, 3, 0, 1)
    cen = (
        cov
        - cov.mean(3, keepdims=True)
        - cov.mean(2, keepdims=True)
        + cov.mean((2, 3), keepdims=True)
    )
    L0 = np.trace(cen, axis1=2, axis2=3) / n
    L1 = np.trace(cen, offset=1, axis1=2, axis2=3) / (n - 1)
    # Wick variance of centered lag-zero cross product of one history.
    variance = ((cen[0, 0] * cen[1, 1]).sum() + (cen[0, 1] * cen[1, 0]).sum()) / n**2
    rng = np.random.default_rng(874031)
    vals, vec = np.linalg.eigh(
        np.block([[cov[0, 0], cov[0, 1]], [cov[1, 0], cov[1, 1]]])
    )
    require(vals.min() > -1e-12, "PSD")
    sample = (vec @ (np.sqrt(vals.clip(min=0)) * rng.normal(size=2 * n))).reshape(2, n)
    sample -= sample.mean(1, keepdims=True)
    return {
        "n": n,
        "empty": empty,
        "expected_lag0": L0.tolist(),
        "expected_lag1": L1.tolist(),
        "cross0_sd": np.sqrt(variance),
        "draw_lag0": (sample @ sample.T / n).tolist(),
        "draw_lag1": (sample[:, :-1] @ sample[:, 1:].T / (n - 1)).tolist(),
    }


def main():
    K = kernels(64)
    A = K.astype(float)
    err = np.max(abs(direct() - A[:7, :, 0]))
    require(err < 1e-13, "independent open walks")
    first = next(i for i, row in enumerate(K) if np.any(row[4:, 0]))
    cases = [price(A, n, p) for n in (8, 16, 32, 64) for p in (False, True)]
    print(first, K[first, :, 0], err, cases[-1])
    write(
        "quiet_cov",
        {
            "seed": 874031,
            "first": first,
            "exact": [list(map(str, m[:, 0])) for m in K],
            "direct_error": err,
            "cases": cases,
            "scope": "Exact quiet infinite port moments; Gaussian covariance control, not native CSR. One origin per plane. Prefix starts at zero. Fresh same seed per covariance. Values before common subthreshold scaling.",
        },
    )


if __name__ == "__main__":
    main()
