"""Full pair response on the common periodic graph, including odd ticks."""

import numpy as np

from .wedge_charge import AMP, MASK, SH, E, F, K, build, replay, require, wedge, write


def main():
    step, data = build()
    basis = np.array(
        [wedge(E, b) for b in (np.eye(8)[:6:2] - np.eye(8)[1:6:2]) / np.sqrt(2)]
    )
    actual = []
    for i, seed in enumerate(basis):
        z = np.zeros((*SH, 28))
        z[0, 0, 0] = seed
        q = np.zeros(SH)
        q[tuple(np.eye(3, dtype=int)[i])] = 0.5
        q[tuple(-np.eye(3, dtype=int)[i])] = -0.5
        _, modes = replay(step, z, q)
        actual.append(modes @ basis.T)
    response = np.stack(actual, -1)
    omega = np.arccos(F)
    vel = np.zeros_like(K)
    vel[MASK] = np.sin(K[MASK]) / (4 * np.sin(omega[MASK, None]))
    M = 4 * vel[..., None] * vel[..., None, :]
    eye = np.eye(3)
    odd = np.cos(K)[..., None] * eye - F[..., None, None] * M
    rows = []
    for t, out in enumerate(response):
        goal = M + np.cos(t * omega)[..., None, None] * (odd if t % 2 else eye - M)
        goal[~MASK] = eye
        err = abs(out - goal)
        idx = np.unravel_index(err.argmax(), err.shape)
        rows.append(
            {
                "t": t,
                "maximum": float(err.max()),
                "idx": list(map(int, idx)),
                "offdiag": float((err * (1 - eye)).max()),
                "dc": float(err[~MASK].max()),
            }
        )
    # Pair consecutive even observations to remove the cosine using the recurrence.
    estimate = (
        response[0] + response[4] - 2 * np.cos(2 * omega)[..., None, None] * response[2]
    )[MASK] / (4 * np.sin(omega[MASK, None, None]) ** 2)
    residual = float(abs(estimate - M[MASK]).max())
    worst = max(r["maximum"] for r in rows)
    print(
        response.size,
        worst,
        residual,
        max(r["offdiag"] for r in rows),
        max(r["dc"] for r in rows),
    )
    require(max(worst, residual) < 1e-11, "all k")
    write(
        "wedge_transfer",
        dict(
            **data,
            amp=AMP,
            shape=SH,
            complex_entries=int(response.size),
            rows=rows,
            retained_error=residual,
            scope="All ordered 3 by 3 entries, unnormalized forward FFT divided by launch amplitude. DC checked separately, no speed inference there.",
        ),
    )


if __name__ == "__main__":
    main()
