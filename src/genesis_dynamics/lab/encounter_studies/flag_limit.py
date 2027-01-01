"""Low-frequency interaction picture for prescribed edge and square insertions."""

import numpy as np

from .flag_square import field, require, write
from .marker_modes import electric, magnetic
from .triggerport import EDGES


def check(q, scale, time):
    k = q / scale
    z = field(k)
    vals, vecs = np.linalg.eigh(z + z.conj().T)
    basis = vecs[:, vals > 0]
    require(basis.shape[1] == 12, "positive cluster rank")
    # Affine iteration in the backward frame sums a constant circulation.
    sites = np.array([[0, 0, 0], [1, 0, 0], [1, 1, 0], [0, 1, 0]])
    loop = np.exp(-1j * sites @ k) @ EDGES[[0, 2, 1, 3]]
    back = z.conj().T
    aug = np.eye(29, dtype=complex)
    aug[:28, :28] = back
    aug[:28, -1] = back @ loop
    total = np.linalg.matrix_power(aug, int(time * scale))[:28, -1]
    impulse = back @ EDGES[0]
    observed = basis @ (basis.conj().T @ np.stack([impulse, total], axis=1))
    r = np.linalg.norm(q)
    n = q / r
    m = np.array([0.0, 0.0, 1.0])
    phase = time * r / 2
    theory = np.stack(
        [
            0.5 * electric[0],
            1j * np.sin(phase) * np.cross(n, m) @ electric
            + (np.cos(phase) - 1) * (m - n * n[2]) @ magnetic,
        ],
        axis=1,
    )
    both = observed.sum(axis=1)
    return float(np.linalg.norm(observed - theory)), float(np.vdot(both, both).real)


def main():
    rows = []
    nodes, weights = np.polynomial.legendre.leggauss(12)
    for t in [1.5, 5.0]:
        r = (nodes + 1) / 2
        w = 1.5 * weights * r**2
        expected = 0.25 + 8 / 3 * (w @ np.sin(t * r / 4) ** 2)
        for scale in [64, 1024, 16384]:
            checks = [
                check(x * d, scale, t)
                for x in r
                for d in np.vstack([np.eye(3), -np.eye(3)])
            ]
            actual = w @ np.array([s for _, s in checks]).reshape(-1, 6).mean(axis=1)
            err = max(
                [e for e, _ in checks]
                + [check(np.array([0.2, -0.4, 0.7]), scale, t)[0]]
            )
            print(t, scale, err, actual, expected)
            require(
                err < 8 / scale and abs(actual - expected) < 8 / scale,
                "modal comparison",
            )
            rows.append(
                {
                    "time": t,
                    "scale": scale,
                    "max_vector_error": err,
                    "mean": actual,
                    "limit_quadrature": expected,
                }
            )
    write(
        "flag_limit",
        {
            "rows": rows,
            "scope": "Prescribed unit +x impulse and continuous xy square circulation. Positive cluster, exp(-ikx), backward free frame. Axis cubature exact for limiting angular polynomial only. Mean squared amplitude before 1/(6 pi squared). No native port generation.",
        },
    )


if __name__ == "__main__":
    main()
