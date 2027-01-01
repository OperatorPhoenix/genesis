"""Folded square B response from the derivative of the full update at zero."""

import numpy as np
from scipy.linalg import block_diag, null_space

from .flag_square import E, G, N, V, field, full, require, wedge, write
from .marker_modes import I, J, magnetic


def run(reverse):
    sites = np.array(G)[[0, 4, 6, 2]][:: (-1 if reverse else 1)]
    direction = np.roll(sites, -1, axis=0) - sites
    basis = np.eye(8)
    local = wedge(
        E, (basis[np.argmax(direction @ V.T, axis=1)] - basis[6]) / np.sqrt(2)
    )
    a = np.vstack([local.T * (-1.0) ** (sites @ q) for q in G]) / np.sqrt(N)
    m = full(block_diag(*(field(np.pi * np.array(q)).real for q in G)), a)
    fixed = null_space(m - np.eye(len(m)), rcond=1e-10)
    b = magnetic @ fixed[:28]
    require(np.linalg.norm(b @ b.T - np.eye(3)) < 1e-12, "fixed B")
    no_a = full(np.eye(28 * N), a)
    rows = []
    cs = np.zeros((3, 3))
    inv = np.zeros_like(cs)
    counts = np.zeros_like(cs)
    for ix, h in enumerate((*np.eye(3), [1, 1, 0], [1, 2, 3])):
        n = h / np.linalg.norm(h)
        k = np.cross(n, np.eye(3)).T
        offset = np.tile((V[I] + V[J]) @ n, N)
        # m(k)=rotation @ diag(exp(i k.offset),I) @ rotation.T @ m(0).
        left = (no_a.T @ fixed)[: 28 * N]
        slope, vec = np.linalg.eigh(left.T @ (offset[:, None] * left))
        proj = b @ vec
        speeds = []
        for v in sorted(abs(slope)):
            if not speeds or v - speeds[-1] > 1e-9:
                speeds.append(float(v))
        weights = []
        for v in speeds:
            p = proj[:, abs(abs(slope) - v) < 1e-9]
            weights.append(p @ p.T)
        moving = sum(weights[1:])
        second = sum(
            4 * v * v * w for v, w in zip(speeds[1:], weights[1:], strict=True)
        )
        q = null_space(n[None, :])
        residual = np.linalg.norm(
            moving - q @ np.linalg.inv(q.T @ np.diag([1, 1, 127 / 121]) @ q) @ q.T
        )
        moment = np.linalg.norm(second - k.T @ np.diag([0.7, 0.7, 1]) @ k)
        require(
            max(residual, moment, np.linalg.norm(sum(weights) - np.eye(3))) < 1e-12,
            "pulse",
        )
        if ix < 3:
            cs += np.linalg.pinv(moving, rcond=1e-10)
            inv += k @ second @ k.T
            counts += np.outer(1 - n, 1 - n)
        rows.append(
            {
                "h": list(h),
                "speeds": speeds,
                "weights": [w.tolist() for w in weights],
                "moving_error": residual,
                "moment_error": moment,
            }
        )
    return {
        "reverse": reverse,
        "A": np.linalg.inv(inv / counts).tolist(),
        "C": (cs / counts).tolist(),
        "rows": rows,
    }


def main():
    controls = [run(False), run(True)]
    for row in controls[0]["rows"]:
        print(
            row["h"],
            np.round(row["speeds"], 7),
            np.round(np.diagonal(row["weights"], axis1=1, axis2=2), 7),
        )
    write(
        "flag_pulse",
        {
            "controls": controls,
            "scope": "Linear section only. Full uniform B including longitudinal stationary term. Grouped absolute eigenvalues of the fixed-space derivative, first group zero up to rounding. Tensor recovery uses three axis matrices.",
        },
    )


if __name__ == "__main__":
    main()
