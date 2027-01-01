"""Diagnostic only. Replace the opposing cross term by a load-only shunt."""

import numpy as np

from .gap_mode import C, T, compile_rows, encode, pack, require, signed_rows, write
from .rail import F, lawstep
from .strain_panel import FILE, materialize, views


def variant(n, mask):
    rows = signed_rows(n, "base")
    for j in range(n):
        for i in mask:
            base = j * 23
            row = rows[base + 22]
            term = (-1, 8, (base + i, base + i + 1))
            row[row.index(term)] = (0, *term[1:])
    return compile_rows(rows)


def monitor(r, h, x, y):
    u = 6 * r / 5 - T
    g = np.roll(h, 1) + np.roll(h, -1)
    den = C + g + 32 * u * u
    return (
        (g + 16 * (x * x + y * y)) / den,
        8 * (u * u - x * x) / den,
        8 * (u * u - y * y) / den,
    )


def exact():
    n = 8
    r = np.full(n, F(7, 50), object)
    u = 6 * r / 5 - T
    x, y, h = [
        np.array([F(i, 10000) for i in line], object)
        for line in (
            [0, 1, 2, 3, 110, 120, -560, 600],
            [0, 0, 1, 2, -50, -250, 260, 75],
            [0, 0, 0, 0, 0, 100, 0, 0],
        )
    ]
    z = pack(encode(u, r, x, y), encode(u, r, 0 * r, 0 * r), h)
    base, dx, dy = monitor(r, h, x, y)
    values = []
    for mask in ((), (4,), (6,), (4, 6)):
        csr, _ = variant(n, mask)
        result = np.array(lawstep(csr, z.ravel().tolist()), object).reshape(n, 23)
        expected = np.maximum(
            0, base + (dx if 4 in mask else 0) + (dy if 6 in mask else 0) - T
        )
        require(np.array_equal(result[:, 22], expected), "exact field")
        if values:
            require(
                np.array_equal(values[0][:, :22], result[:, :22]), "other receivers"
            )
        values.append(result)
    return int(sum(base < T)), int(sum(values[1][:, 22] - values[0][:, 22] != dx))


def run():
    clipped, changed = exact()
    raw = np.load(FILE, allow_pickle=False)["local"]
    # Only interior 15 receivers, their complete neighborhoods are present.
    z = raw[:, 0].transpose(1, 0, 2).reshape(7, -1)
    data = materialize(views(z))
    r, _, h, x, y = z[:5]
    base, dx, dy = monitor(r, h, r * x, r * y)
    errors = []
    for mask in ((), (4,), (6,), (4, 6)):
        _, st = variant(len(r), mask)
        out = st.step(data.ravel()).reshape(data.shape)
        expected = np.maximum(
            0, base + (dx if 4 in mask else 0) + (dy if 6 in mask else 0) - float(T)
        )
        err = float(abs((out[:, 22] - expected).reshape(-1, 17)[:, 1:-1]).max())
        require(err < 1e-13, "native field")
        errors.append(err)
    print(clipped, changed, errors)
    write(
        "opposition", {"exact_clipped": clipped, "changed_x": changed, "errors": errors}
    )


if __name__ == "__main__":
    run()
