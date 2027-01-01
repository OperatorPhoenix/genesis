"""Exact free wing on one moving parity. Rows at depth p have denominator 5**p."""

from .stock_filter import require


def rows(r):
    """Return outward x and inward y samples in order, newest pair last."""
    if type(r) is not int or r < 1:
        raise ValueError("positive wing length required")
    basis = [tuple(int(i == j) for j in range(2 * r)) for i in range(2 * r)]
    x, y = basis[::2], basis[1::2]
    while x:
        yield x[0], y[-1]
        pairs = list(zip(x[1:], y[:-1], strict=True))
        x = [tuple(3 * u - 4 * v for u, v in zip(a, b, strict=True)) for a, b in pairs]
        y = [tuple(4 * u + 3 * v for u, v in zip(a, b, strict=True)) for a, b in pairs]


def check(r):
    """Compare both boundaries against a full free walk on all impulse columns."""
    edges = list(rows(r))
    for p, (left, right) in enumerate(edges):
        require(left[2 * p] == 3**p and not any(left[2 * p + 1 :]), "outward pivot")
        for side, row in enumerate((left, right)):
            for q, pair in enumerate(edges):
                for other, col in enumerate(pair):
                    dot = sum(u * v for u, v in zip(row, col, strict=True))
                    require(
                        dot == (25**p if (p, side) == (q, other) else 0), "row Gram"
                    )
    end = -2 * (r - 1)
    for col in range(2 * r):
        state = {-2 * (col // 2): (1 - col % 2, col % 2)}
        for p, (left, right) in enumerate(edges):
            require(
                state.get(-p, (0, 0))[0] == left[col]
                and state.get(end + p, (0, 0))[1] == right[col],
                "lab frame",
            )
            nxt = {}
            for j in range(end - p - 1, p + 2, 2):
                u = state.get(j - 1, (0, 0))[0]
                v = state.get(j + 1, (0, 0))[1]
                nxt[j] = (3 * u - 4 * v, 4 * u + 3 * v)
            state = nxt
    return edges
