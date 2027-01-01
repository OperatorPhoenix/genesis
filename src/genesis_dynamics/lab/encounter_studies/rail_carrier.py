"""Uniform nonzero-carrier first impact. Velocity coordinates in the interior."""

import json

import mpmath as mp
import numpy as np
from scipy.integrate import solve_ivp

from .audit import OUT
from .rail_flight import Scalar, require, write

A = 3 / 55


def coast(z, l, f, v, n):
    # This is the exact paired interior recurrence expressed in mean velocity.
    for _ in range(n):
        power = z.real * z.real + z.imag * z.imag
        coeff = (1 + 4 * f) / (1 - power)
        v += coeff * power
        f += v
        z, l = coeff * z - l, z
    return z, l, f, v


def charge(z, l):
    return (l.conjugate() * z).imag


def contact(model, state):
    # F,G means and scalar contrasts, then carrier and lag means and complex contrasts.

    def copy(pair):
        d, x = pair
        return -model.base * d / (1 + d), x / (1 + d)

    def linear(p, d):
        return -model.base * d / (1 + d), p / (1 + d)

    f1, g1, z1, l1 = map(copy, state)
    f2, g2, z2, l2 = map(copy, (f1, g1, z1, l1))
    b = linear(z1[1] / 2, z1[0] / 2)
    f3, g3, z3, l3, b3 = map(copy, (f2, g2, z2, l2, b))
    num = model.pair(
        2 * f2[1] + (z2[1].conjugate() * b[1]).real,
        2 * f2[0] + 2 * model.product(z2[0], b[0]),
    )
    f4, z4, l4, b4 = map(copy, (f3, z3, l3, b3))
    aux = model.pair(f3[1] + g3[1] / 2, f3[0] + g3[0] / 2)
    norm = abs(z3[1]) ** 2
    turn = model.pair(
        num[1] / (1 - norm),
        (model.load(num) + (6 * model.u + 2) * model.product(z3[0], z3[0]))
        / (1 - norm),
    )
    out = model.pair(2 * (turn[1] - aux[1]), 2 * (model.load(turn) + model.load(aux)))
    znew = linear(
        2 * b4[1] - l4[1] + 2 * z4[1] * turn[1],
        2 * b4[0] + l4[0] + 2 * model.product(z4[0], model.load(turn)),
    )
    result = (out, copy(f4), znew, copy(z4))
    require(all(abs(d) + abs(x) < model.u for d, x in result), "main slots")
    return result, (num, turn, aux)


def prediction():
    def force(t, x):
        c = 0.5 + 2 * x[0]
        return [x[1], 2 * c / (0.75 * (1 - c * c)) ** 0.5]

    def hit(t, x):
        return x[0] - A

    hit.terminal = True
    sol = solve_ivp(force, [0, 1], [0, 0], events=hit, rtol=2e-13, atol=1e-15)
    return sol.t[-1], sol.y[1, -1]


def trial(n, phase, t0, v0):
    r = t0 / n
    iterations = []
    for _ in range(6):
        z, l, f, v = coast(r, 1j * r, 0.0, 0.0, n)
        err = (f - A) / v - phase
        iterations.append([r, err])
        if abs(err) < 1e-6:
            break
        r -= err * r / n
    require(abs(err) < 1e-4 and f - v < A < f, "phase")
    with mp.workdps(80):
        model = Scalar(mp.mpf)
        state = ((0, mp.mpf(f)), (0, mp.mpf(f) - v), (0, mp.mpc(z)), (0, mp.mpc(l)))
        frames = []
        q = charge(z, l)
        for j in range(25):
            (dm, F), (dg, G), (dz, Z), (dl, L) = state
            gain = (G - F) / v
            ratio = charge(Z, L) / q
            state, signals = contact(model, state)
            frames.append(
                {
                    "j": j,
                    "F": float(F),
                    "velocity_ratio": float(gain),
                    "Q_ratio": float(ratio),
                    "loss_slope": float((1 - ratio) / v),
                    "means": list(map(float, [dm, dg, dz, dl])),
                    "special": [[float(a), float(b)] for a, b in signals],
                }
            )
        tail = float(max(map(abs, (dm, dg, dz, dl))))
        require(tail < 1e-70, "discarded mean tail")
        F, V, Z, L = float(F), float(F - G), complex(Z), complex(L)
    start = F
    for k in range(1, 6 * n + 1):
        p = Z.real * Z.real + Z.imag * Z.imag
        c = (1 + 4 * F) / (1 - p)
        V += c * p
        F += V
        Z, L = c * Z - L, Z
        if V >= 0 or F <= -A:
            break
    outcome = "turn" if V >= 0 else "opposite" if F <= -A else "horizon"
    print(
        n,
        phase,
        r,
        err,
        v / r,
        float(gain),
        frames[-1]["loss_slope"],
        outcome,
        k,
        F,
        V / r,
        flush=True,
    )
    return {
        "n": n,
        "phase": phase,
        "r": r,
        "iterations": iterations,
        "v": v,
        "speed_error": v / r - v0,
        "Q_in_error": q / r**2 + 1,
        "frames": frames,
        "tail": tail,
        "resume": start,
        "outcome": outcome,
        "additional": k,
        "F_end": F,
        "V_end": V,
        "Q_end_error": (charge(Z, L) - q * float(ratio)) / r**2,
    }


def compare_native():
    data = json.loads((OUT / "rail_crossing.json").read_bytes())
    model = Scalar()
    peak = 0.0
    for row in data["rows"]:
        v = row["v"]
        f = np.sign(v) * model.A + row["phase"] * v
        z = abs(v) * row["carrier"]
        state = ((0, f), (0, f - v), (0, z), (0, 1j * z))
        for record in row["trace"]:
            (a, F), (b, G), (c, Z), (d, L) = state
            peak = max(
                peak,
                max(
                    abs(
                        np.array(record["contrast"])
                        - [Z.real, Z.imag, F, L.real, L.imag, G]
                    )
                ),
                max(abs(np.array(record["mean"]) - model.u - [c, c, a, d, d, b])),
            )
            state, _ = contact(model, state)
    print("native deviation", peak)
    require(peak < 1e-11, "means and contrasts")
    return peak, data["raw_sha256"]


def main():
    peak, sha = compare_native()
    t0, v0 = prediction()
    print(t0, v0, flush=True)
    rows = [
        trial(n, phase, t0, v0)
        for n in (20000, 200000, 2000000)
        for phase in (0.5, 0.125)
    ]
    write(
        "rail_carrier",
        {
            "scope": "Reduced uniform reciprocal recurrence. Both hands combined as a complex number. Binary64 ideal interior, 80-digit exact-form impact means through 24 sections then discard reported small means and coast to turning or opposite wall. Phase residual uses observed first crossing. No raw large-time run or rigorous tail bound.",
            "native_peak": peak,
            "native_source_raw": sha,
            "time": t0,
            "speed": v0,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
