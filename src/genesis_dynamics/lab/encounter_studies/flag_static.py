"""Infinite-lattice quadrature for the static projected edge Gram matrix."""

import numpy as np

from .audit import write
from .stock_filter import require


def price(order):
    # Integral over kz of 1/(a±cos kz) is 1/sqrt(a²-1).
    # Duffy triangles x=pi*u, y=x*v and their transpose handle the origin.
    grid, w = np.polynomial.legendre.leggauss(order)
    u = (grid[:, None] + 1) / 2
    x = np.pi * u
    y = x * (grid[None, :] + 1) / 2
    dx = 2 * np.sin(x / 2) ** 2
    dy = 2 * np.sin(y / 2) ** 2
    d = dx + dy
    kernel = (1 / np.sqrt(d * (2 + d)) + 1 / np.sqrt((6 - d) * (8 - d))) / 4
    weight = u * w[:, None] * w[None, :] / 4
    cx, cy = np.cos(2 * x), np.cos(2 * y)
    g, gx, gy = [
        float((weight * kernel * a).sum())
        for a in (d, dx * cx + dy * cy, dx * cy + dy * cx)
    ]
    return {
        "order": order,
        "G": [g, gx, gy],
        "induced": [-gx / g, -gy / g],
        "min_two_port": min(g - abs(gx), g - abs(gy)),
    }


def main():
    panel = [price(n) for n in (12, 24, 48, 96)]
    print(panel)
    require(
        max(abs(np.subtract(panel[-1]["G"], panel[-2]["G"]))) < 1e-12,
        "quadrature agreement",
    )
    write(
        "flag_static",
        {
            "panel": panel,
            "scope": "Infinite cubic lattice. G entries origin, 2x, 2y. Induced is minus off-diagonal divided by diagonal for a single active port. Floating quadrature only.",
        },
    )


if __name__ == "__main__":
    main()
