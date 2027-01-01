"""Two band-edge controls on an invariant periodic slab of the reciprocal section.
Rows store even and odd x+y+z. No continuum orbit or full raw circuit run.
"""

import numpy as np

from .audit import write
from .stock_filter import require


def plus(f):
    return np.roll(f[::-1], -1, axis=1)


def P(f):
    return (2 * f + 4 * f[::-1] + plus(f) + np.roll(f[::-1], 1, axis=1)) / 8


def dot(x, y):
    return (x.conj() * y).real


def energy(z, lag):
    return (abs(z) ** 2 + abs(lag) ** 2 - dot(z, P(lag))).sum()


def charge(z, lag):
    return (lag.conj() * z).imag.sum()


def velocity(z, q):
    return -(z.conj() * plus(z)).imag.sum() / (8 * q)


def evolve(z, lag, f, n):
    prev = f
    q = charge(z, lag)
    peak = 0.0
    drift = 0.0
    samples = []
    for j in range(1, n + 1):
        bz = P(z) / 2
        num = f + P(f) + dot(z, bz)
        t = num / (1 - abs(z) ** 2)
        z, lag = 2 * (bz + t * z) - lag, z
        f, prev = 2 * (t - f) - prev, f
        drift = max(drift, abs(charge(z, lag) / q - 1))
        peak = max(
            peak,
            np.max(
                np.abs([z, lag, f, prev, num, t, prev + (2 * t - 2 * prev - f) / 2])
            ),
        )
        if j in (1, n // 2, n):
            samples.append([j, velocity(z, q)])
    final = []
    for d in (1, -1):
        mode = (z + d * z[::-1]) / 2
        final.append(
            [
                charge(mode, (lag + d * lag[::-1]) / 2),
                -(mode.conj() * plus(mode)).imag.sum() / 8,
            ]
        )
    return {
        "final_projected_Q_current": final,
        "samples": samples,
        "peak": peak,
        "relative_charge_error": drift,
    }


def trial(H, d, hand):
    h = 1 / H
    x = np.arange(-6 * H, 6 * H) * h
    envelope = np.cos(np.pi * np.clip(x, -1, 1) / 2) ** 4
    signs = np.array([1, d])[:, None]
    z = signs * envelope * h**2
    c = 0.5 if d == 1 else 0.25
    s = np.sqrt(1 - c * c)
    lag = z * d * (c - 1j * hand * s)
    norm = (z * z).sum()
    q = charge(z, lag)
    # Linear throughout the causal cone, continuous periodic extension.
    pot = (
        np.broadcast_to(np.clip(x, -3, 3) * np.minimum(1, (6 - abs(x)) / 3), z.shape)
        * h**2
    )
    forward = evolve(z, lag, pot, H)
    reverse = evolve(z, lag, -pot, H)
    response = [
        (b[1] - a[1]) / (2 * a[0] * h**3)
        for a, b in zip(reverse["samples"], forward["samples"])
    ]
    # Slow velocity +1 via common phase on both times. Measure curvature also
    # from the symmetric energy difference without using the bond formula.
    k = 8 * s
    phase = np.exp(-1j * hand * k * x)
    base = energy(z, lag)
    cost = (
        energy(z * phase, lag * phase)
        + energy(z * phase.conj(), lag * phase.conj())
        - 2 * base
    ) / (norm * h * h)
    vel = velocity(z * phase, q) / h
    overlap = d * dot(z, plus(z)).sum() / norm
    exact = 16 * c * s * s * overlap * np.sinc(k * h / (2 * np.pi)) ** 2
    require(
        abs(cost - exact) < 1e-9
        and abs(vel - overlap * np.sinc(k * h / np.pi)) < 1e-11,
        "twist energy and velocity",
    )
    require(abs(q / norm - hand * d * s) < 1e-12, "temporal alias charge")
    return {
        "H": H,
        "d": d,
        "hand": hand,
        "charge_per_norm": q / norm,
        "response": response,
        "rejected_h4_final": response[-1] / h,
        "expected": d / (4 * s * s),
        "plus": forward,
        "minus": reverse,
        "boost_velocity": vel,
        "boost_cost": cost,
        "expected_cost": 16 * c * s * s,
        "rest": base / norm,
        "ratio": cost / (4 * base / norm),
        "expected_ratio": 2 * c,
    }


def mixed(H):
    x = np.arange(-6 * H, 6 * H) / H
    u = np.cos(np.pi * np.clip(x, -1, 1) / 2) ** 4
    a = np.stack([u, u]) / H**2
    b = np.stack([u, -u]) / H**2

    def source(z):
        bz = P(z) / 2
        t = dot(z, bz) / (1 - abs(z) ** 2)
        return 2 * dot(z, bz + t * z).sum() / np.sum(a * a)

    # Instantaneous scalar acceleration at F=0, both transverse parity slots.
    return [source(z) for z in (a, b, a + b, a - b, a + 1j * b, a + np.sqrt(2) * b)]


def simultaneous(H, hand):
    x = np.arange(-6 * H, 6 * H) / H
    u = np.cos(np.pi * np.clip(x, -1, 1) / 2) ** 4 / H**2
    a = np.stack([u, u])
    b = np.stack([u, -u]) * 0.75
    lag = a * (0.5 - 1j * np.sqrt(0.75)) - b * (0.25 - 1j * hand * np.sqrt(15 / 16))
    pot = (
        np.broadcast_to(np.clip(x, -3, 3) * np.minimum(1, (6 - abs(x)) / 3), a.shape)
        / H**2
    )
    pair = [evolve(a + b, lag, sign * pot, H) for sign in [-1, 1]]
    data = np.array([p["final_projected_Q_current"] for p in pair])
    q0 = np.array([charge(a, lag), charge(b, lag)])
    # A projected current ratio is a diagnostic, not a separate conservation law.
    vel = data[:, :, 1] / data[:, :, 0]
    return {
        "H": H,
        "corner_hand": hand,
        "response": ((vel[1] - vel[0]) * H**2 / 2).tolist(),
        "initial_Q": q0.tolist(),
        "evolutions": pair,
    }


def main():
    grid = [16, 32, 64, 128]
    rows = [trial(H, d, hand) for H in grid for d in [1, -1] for hand in [1, -1]]
    mu = [mixed(H) for H in grid]
    for row in rows[::2]:
        print(
            row["H"],
            row["d"],
            row["response"],
            row["boost_velocity"],
            row["boost_cost"],
            row["ratio"],
        )
    print(mu)
    joint = [simultaneous(H, h) for H in grid for h in (1, -1)]
    print("joint", [r["response"] for r in joint])
    write(
        "two_band",
        {
            "scope": "Reduced invariant 12H by even by even periodic slab. h=1/H. Spatial label d=+1 uniform or -1 full checkerboard including temporal alias. Hand refers to envelope. Initial lag has no gradient correction. Scalar slots equal at launch, no forcing after launch. Short response and boost tests only.",
            "rows": rows,
            "joint": joint,
            "joint_definition": "Uniform hand +, checker amplitude .75. Negative then positive prepared gradient. Final parity-projected current divided by projected Q, no separate conservation assumed.",
            "source": mu,
            "source_order": [
                "plus",
                "minus",
                "sum",
                "difference",
                "quadrature",
                "sqrt2_minus_added",
            ],
            "response": "Signed centered difference of exact next charge displacements at steps 1,H/2,H divided by n h^3. The rejected h^4 scout denominator adds a spurious factor H. Velocity in samples is sites per section.",
            "boost": "Symmetric carrier energy excess times two per squared norm per h squared, target unit slow speed. Scalar and interaction unchanged by twist.",
        },
    )
    require(
        all(a["response"] == b["response"] for a, b in zip(rows[::2], rows[1::2])),
        "conjugate signs",
    )
    require(
        all(
            r[k]["peak"] < 6 / 55 and r[k]["relative_charge_error"] < 1e-10
            for r in rows
            for k in ["plus", "minus"]
        ),
        "guard and circulation",
    )


if __name__ == "__main__":
    main()
