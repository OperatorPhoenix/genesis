"""Match propagating and evanescent plane waves across a quiet +x sheet."""

import numpy as np
from scipy.linalg import null_space

from .flag_square import V, electric, field, require, write
from .marker_modes import I, J
from .triggerport import EDGES


def solve(k):
    f = (3 + np.cos(k)) / 4
    omega = 2 * np.arcsin(np.sin(k / 2) / 2)
    lam = np.exp(-1j * omega)
    decay = np.arccosh(4 * f + 3)

    def modes(q, count):
        z = field(np.array([0, 0, q]))
        m = null_space(lam * np.eye(28) - z, rcond=1e-11)
        require(m.shape == (28, count), "open or closed multiplicity")
        if count == 2:
            m = m @ np.linalg.inv(electric[:2] @ m)
        return m

    # 28 unknowns at zero, one storage slot, six outgoing modes per side.
    trial = np.zeros((5, 28, 43), complex)
    trial[2, :, :28] = np.eye(28)
    for side, start in ((-1, 29), (1, 35)):
        o = modes(side * k, 2)
        ev = modes(np.pi + 1j * side * decay, 4)
        for depth in (1, 2):
            row = trial[2 + side * depth]
            row[:, start : start + 2] = o * np.exp(1j * k * depth)
            row[:, start + 2 : start + 6] = ev * (-np.exp(-decay)) ** depth
            if side == -1:
                row[:, 41:] = modes(k, 2) * np.exp(-1j * k * depth)
    z0 = field(np.zeros(3))
    a = EDGES[0]
    shifts = (-V[I, 2] - V[J, 2]).astype(int)
    eq = []
    for site in (1, 2, 3):
        w = (z0 @ trial)[site - shifts, np.arange(28)]
        if site == 2:
            stored = np.eye(43)[28]
            incident = a @ w
            eq.append((lam * stored + incident)[None, :])
            w = w + np.outer(a, stored - incident)
        eq.append(lam * trial[site] - w)
    system = np.vstack(eq)
    sol, _, rank, _ = np.linalg.lstsq(system[:, :41], -system[:, 41:], rcond=1e-11)
    r, t = sol[29:31], sol[35:37]
    real = np.sin(omega) / (2 * np.sin(k))
    imag = np.tan(omega / 2) / 2 + 3 * np.sin(omega) / (
        8 * np.sqrt((f + 0.75) ** 2 - 1 / 16)
    )
    predicted = np.diag([-real / (real - 1j * imag), 0])
    err = max(np.linalg.norm(r - predicted), np.linalg.norm(t - np.eye(2) - predicted))
    residual = np.linalg.norm(system[:, :41] @ sol + system[:, 41:])
    flux = np.linalg.norm(r.conj().T @ r + t.conj().T @ t - np.eye(2))
    print(k, rank, r[0, 0], err, residual, flux)
    require(rank == 41 and max(err, residual, flux) < 1e-9, "sheet matching")
    return {
        "k": k,
        "rank": int(rank),
        "residual": residual,
        "reflection": np.stack([r.real, r.imag], axis=-1).tolist(),
        "transmission": np.stack([t.real, t.imag], axis=-1).tolist(),
        "flux_error": flux,
        "amplitude_error": err,
    }


def main():
    rows = [solve(k) for k in (0.0001, 0.001, 0.01, 0.1, 0.5, 1.0, 2.0, 3.0)]
    write(
        "flag_sheet",
        {
            "rows": rows,
            "scope": "Quiet resolved normal incidence from negative z on one complete +x plane in idle bulk. Unit transverse electric amplitude, exp(i k z - i omega n). Matrix entries [real,imag]. Modal comparison only.",
        },
    )


if __name__ == "__main__":
    main()
