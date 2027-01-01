"""Infinite plane quadrature of current-state overlap and signed cyclic z field."""

import numpy as np

from .flag_square import require, write


def integrate(order):
    g, w = np.polynomial.legendre.leggauss(order)
    t = (g + 1) * np.pi / 2
    t = np.r_[t, -t]
    w = np.tile(w / 4, 2)
    x, y = t[:, None], t[None, :]
    shape = (len(t), len(t))
    u, v = np.cos(x), np.cos(y)
    a, b = np.exp(-1j * x), np.exp(-1j * y)

    # Four moving labels and one rest. All other components vanish.
    def labels(reverse):
        r = [b, a, 1, a * b] if reverse else [1, a * b, a, b]
        return [j / np.sqrt(2) for j in (*r, -(1 + a) * (1 + b))]

    def swap(z):
        return [a.conj() * z[1], a * z[0], b.conj() * z[3], b * z[2], z[4]]

    def dot(z, h):
        return sum(np.conj(j) * k for j, k in zip(z, h, strict=True))

    def wedge(z):
        return (
            1j
            * (np.sin(x) * (z[2] - z[3]) - np.sin(y) * (z[0] - z[1]))
            / (2 * np.sqrt(2))
        )

    source = labels(False)
    A = 3 - u - v
    B = 5 + u + v
    low = np.sqrt((A - 1) * (A + 1))
    high = np.sqrt(B * B - 1)
    rows = []
    for reverse in (False, True):
        target = labels(reverse)
        other = swap(target)
        require(
            abs(sum(target) - sum(other)).max() < 1e-12
            and abs(sum(target)).max() < 1e-12,
            "closed loop",
        )
        # For (P + f Q)/(2(1-f²)) integrate each simple fraction over kz.
        p = dot(source, target)
        q = -dot(source, other)
        e = -wedge(other)
        h = wedge(target)
        for axis in ("x", "z"):
            for d in (1, 2, 3, 4, 6, 12, 24, 48):
                if d == 1 and axis == "x":
                    continue
                shift = d if axis == "z" else 0
                phase = np.exp(1j * x * d) if axis == "x" else np.ones(shape)
                l = phase / (low * (A + low) ** shift)
                r = phase / (high * (-B - high) ** shift)

                def mean(c, v, l=l, r=r):
                    value = w @ ((c + v) * l + (c - v) * r) @ w
                    require(abs(value.imag) < 1e-11, "real")
                    return float(value.real)

                gram = mean(p, q)
                bz = mean(e, h)
                limit = (
                    (2 if axis == "z" else -1) * (-1 if reverse else 1) / (4 * np.pi)
                )
                rows.append(
                    {
                        "axis": axis,
                        "d": d,
                        "reverse": reverse,
                        "T12": gram,
                        "Bz": bz,
                        "T_scaled": d**3 * gram,
                        "B_scaled": d**3 * bz,
                        "limit": limit,
                    }
                )
    return rows


def main():
    coarse = integrate(160)
    fine = integrate(208)
    err = max(
        abs(a[k] - b[k])
        for a, b in zip(coarse, fine, strict=True)
        for k in ("T12", "Bz")
    )
    require(err < 1e-12, "quadrature convergence")
    print(err)
    for row in fine:
        if row["d"] in (2, 3, 48):
            print(row)
    write(
        "flag_loopfield",
        {
            "rows": fine,
            "max_order_difference": err,
            "scope": "Infinite quadrature, kz analytic then split real axes ± on x,y at Gauss orders 160 and 208. Bz at integer displacement from launch corner. T12 for target orientation at separation from positive loop. Numerical, no native time evolution.",
        },
    )


if __name__ == "__main__":
    main()
