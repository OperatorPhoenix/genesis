"""Finite Fourier checks of the conditional affine reader intercept.

Use a band-diagonal position operator, symmetrized with Q. On constant
Fourier input its matrix is the sum over bands of i q_s [P_s,P'_s]/2.
A commuting translation-invariant correction has zero contrast for the
two chosen launch vectors. The filter assumes the two-wing reduction.
"""

from dataclasses import dataclass

import numpy as np

from .flash_offset import D
from .flash_offset import F as flash
from .plane import require, write


@dataclass(frozen=True)
class CenterScope:
    homogeneous_local: bool
    nonnegative_conserved_weak: bool
    affine_weak: bool
    affine_zero_field_reference: bool
    affine_both_signs_and_absent: bool
    nonzero_reader_quadratic: bool

    def obstruction(self):
        return True if all(vars(self).values()) else None


def sample(n):
    k = 2 * np.pi * np.arange(n) / n
    a, b = 0.6, 0.8
    c = np.cos(k)
    h = 1 - a * a * c * c
    unit = np.eye(2)
    w = np.array([[a, -b], [b, a]]) * np.exp(1j * k[:, None, None] * np.array([-1, 1]))
    spin = 1j * (w - a * c[:, None, None] * unit)
    t = spin / np.sqrt(h[:, None, None])
    # Differentiate periodic projectors spectrally, independently of the proposed integral.
    derivative = np.fft.ifft(
        (1j * np.fft.fftfreq(n) * n)[:, None, None] * np.fft.fft(t, axis=0), axis=0
    )
    comm = (t @ derivative - derivative @ t) / 4
    d = 2 * flash / (1 + flash**2)
    vec = np.array([[2 + flash, 1 - 2 * flash], [2 - flash, 1 + 2 * flash]]) / D
    # Exact projector difference divided by d, avoiding near-cancellation.
    contrast = np.array([[b, -a], [-a, -b]])
    require(
        np.max(abs(np.outer(vec[0], vec[0]) - np.outer(vec[1], vec[1]) - d * contrast))
        < 1e-15,
        "launch",
    )
    rows = []
    for name, f in [
        ("power", np.ones(n)),
        ("energy", h),
        ("plus", h * (1 + np.cos(2 * k))),
        ("minus", h * (1 - np.cos(2 * k))),
        ("square", (1 + 0.4 * np.cos(2 * k) - 0.7 * np.cos(6 * k)) ** 2),
        ("zeros", np.sin(4 * k) ** 2),
    ]:
        for label, g in [
            ("scalar", 0 * f),
            ("tilt", f * np.sin(k)),
            ("mixed", f * (0.45 * np.sin(3 * k) - 0.55 * np.sin(7 * k))),
        ]:
            q = f[:, None, None] * unit + g[:, None, None] * spin
            require(
                np.linalg.eigvalsh(q).min() > -1e-13
                and abs(q @ w - w @ q).max() < 1e-14,
                "positive commuting",
            )
            moment = np.zeros_like(q)
            for sign in (-1, 1):
                projector = (unit + sign * t) / 2
                weight = np.trace(q @ projector, axis1=1, axis2=2).real
                moment += 0.5j * weight[:, None, None] * comm
            require(
                abs(moment - 0.5j * (q @ comm + comm @ q)).max() < 1e-12,
                "symmetrized position",
            )
            actual = np.trace(moment.mean(0) @ contrast).real
            correction = np.trace(q.mean(0) @ contrast)
            expected = b * np.mean(f / h)
            lower = b * f.mean()
            require(
                abs(correction) < 1e-12
                and abs(actual - expected) < 1e-12
                and actual >= lower - 1e-13
                and lower > 0,
                "intercept",
            )
            rows.append(
                {
                    "weight": name,
                    "tilt": label,
                    "ratio": actual,
                    "expected": expected,
                    "lower": lower,
                    "shift": d * actual,
                    "correction": float(abs(correction)),
                }
            )
    return rows


def run():
    rows = sample(1024)
    coarse = sample(256)
    error = max(abs(p["ratio"] - q["ratio"]) for p, q in zip(rows, coarse))
    require(error < 1e-12, "grid check")
    print(error, [(r["weight"], r["ratio"]) for r in rows[::3]])
    write(
        "positive_offset",
        {
            "rows": rows,
            "grid_error": error,
            "scope": vars(CenterScope(True, True, True, True, True, True)),
        },
    )


if __name__ == "__main__":
    run()
