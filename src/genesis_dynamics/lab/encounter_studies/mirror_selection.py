"""Mirrored finite packet checks. The all-gap scalar conclusion is conditional."""

from dataclasses import dataclass
from fractions import Fraction as F

import numpy as np

from .flash_pair import (
    N,
    cases,
    launch,
    metrics,
    r,
    radius,
    require,
    rule,
    transport,
    wave,
    write,
)
from .sign_score import evolve


@dataclass(frozen=True)
class Selection:
    scalar_laurent: bool
    reflection_even: bool
    parity_invariant: bool
    conserved_all_mirrored_gaps: bool
    no_mixed_compensation: bool
    affine_local_moment_forces_H_divisor: bool

    def restriction(self):
        if not all(
            (
                self.scalar_laurent,
                self.reflection_even,
                self.parity_invariant,
                self.conserved_all_mirrored_gaps,
                self.no_mixed_compensation,
            )
        ):
            return None
        # g_{2m+2} = -6 g_{2m} for m>=2. Finite support kills the tail.
        # A remaining g0 + 2g2 cos(2k) divisible by H must be a multiple.
        return (
            "multiple of H"
            if self.affine_local_moment_forces_H_divisor
            else "lags 0 and 2 only"
        )


def correlation(q):
    return sum(np.correlate(v, v, "full")[N - 1 :] for v in q)


def filtered(q, shift):
    return np.array(
        [metrics((q + s * np.roll(q, shift, axis=1)) / np.sqrt(2))[0] for s in (1, -1)]
    )


def gap4(xi):
    # Only the trigger parity can reach this site. Integer walk, D norm sqrt(10).
    z = np.zeros((2, 21), int)
    z[:, 8] = [3, -1]
    z[:, 12] = [xi, 3 * xi]
    for _ in range(4):
        l, h = np.roll(z[0], 1), np.roll(z[1], -1)
        z = np.stack((3 * l - 4 * h, 4 * l + 3 * h))
    ratio = F(51, 50) ** 2 * F(int(z[:, 10] @ z[:, 10]), 10 * 5**8)
    value = (ratio - 1) / 2**20
    require(value == F(49867, 51200000000000), "gap four")
    return ratio, value


def run():
    _, st = rule(N, "base")
    rows = []
    for args in cases():
        L, xi, sig, p, lam = args
        if L != 4 and not (L >= 5 and L % 2 and sig == -xi):
            continue
        frames = evolve(st, launch(*args), 9 if L == 4 else 2)
        if L == 4:
            ratio, value = gap4(xi)
            amp = wave(frames[8, :, :8])[:, N // 2 + 2] / radius
            measured = frames[9, N // 2 + 2, 22]
            rr = (frames[8, N // 2 + 2, 0] - frames[8, N // 2 + 2, 1]) / 2
            require(
                abs(rr - r) < 1e-14
                and abs(amp @ amp - float(ratio)) < 1e-11
                and abs(measured - float(value)) < 1e-16,
                "reflash",
            )
            rows.append(
                {
                    "args": args,
                    "ratio": str(ratio),
                    "exact": str(value),
                    "measured": float(measured),
                    "radius_error": float(rr - r),
                }
            )
            continue
        q = transport(wave(frames[0, :, :8]) / radius)
        y = wave(frames[2, :, :8]) / radius
        delta = correlation(y) - correlation(q)
        f = 2**-20 * (lam * lam - 1)
        expected = np.zeros(N)
        expected[[L - 1, L + 1]] = (
            np.array([12, 2]) * lam * p * (sig - xi) * f / np.sqrt(50 * (1 + f * f))
        )
        diff = filtered(y, L - 3) - filtered(q, L - 3)
        base = metrics(y) - metrics(q)
        target = np.array([-0.09, 0.09]) * expected[L - 1]
        err = float(abs(delta - expected).max())
        print(args, delta[[L - 1, L + 1]], diff, err, max(abs(diff - target)))
        require(
            err < 1e-11 and max(abs(diff - target)) < 1e-11 and max(abs(base)) < 1e-11,
            "native",
        )
        rows.append(
            {
                "args": args,
                "delta": delta.tolist(),
                "filtered": diff.tolist(),
                "target": target.tolist(),
                "error": err,
                "ordinary": base.tolist(),
            }
        )
    write(
        "mirror_selection",
        {"rows": rows, "scope": vars(Selection(True, True, True, True, True, True))},
    )


if __name__ == "__main__":
    run()
