"""Uniform reciprocal section exit controls, independent of cell volume."""

from fractions import Fraction
from math import sqrt

from scipy.integrate import solve_ivp

from .audit import write
from .stock_filter import require

U = 6 / 55


def reference():
    def flow(t, y):
        c = 0.5 + 2 * y[0]
        return y[1], sqrt(3) * c / sqrt(1 - c * c)

    def stop(t, y):
        return U / 2 - y[0]

    stop.terminal = True
    sol = solve_ivp(
        flow, [0, 0.36], [0, 0], method="DOP853", events=stop, rtol=1e-12, atol=1e-14
    )
    require(sol.status == 1, "averaged mean crossing")
    return sol.t[-1]


def trial(k):
    r = 2.0**-k
    F = lag = 0.0
    z, old = r, r * complex(0.5, -sqrt(0.75))
    worst = 0.0
    margin = U
    for n in range(2**k):
        dot = (old.conjugate() * z).real
        energy = (
            (F - lag) ** 2 + abs(z) ** 2 + abs(old) ** 2 - dot - 2 * (F + lag) * dot
        )
        charge = (old.conjugate() * z).imag
        worst = max(worst, abs(energy / r**2 - 1.5), abs(charge / r**2 - sqrt(0.75)))
        num = 2 * F + 0.5 * abs(z) ** 2
        T = num / (1 - abs(z) ** 2)
        rows = [z.real, z.imag, old.real, old.imag, F, lag, num, F + lag / 2, T]
        if any(abs(x) >= U for x in rows):
            require(
                n > 0 and all(abs(x) < U for x in rows[:6]), "valid incoming section"
            )
            return {
                "k": k,
                "r": r,
                "n": n,
                "scaled_time": n * r,
                "first_row": "numerator" if abs(num) >= U else "T",
                "mean": F,
                "numerator": num,
                "T": T,
                "prior_margin": margin,
                "max_scaled_H_Q_error": worst,
            }
        margin = min(margin, U - max(map(abs, rows)))
        z, old = (1 + 2 * T) * z - old, z
        F, lag = 2 * (T - F) - lag, F
    raise ArithmeticError("exit unresolved")


def main():
    u = Fraction(6, 55)
    low = 1 - (Fraction(1, 4) + u) * (Fraction(1, 2) + u)
    controls = []
    for c in [Fraction(9, 10), Fraction(24, 25), Fraction(33, 20)]:
        # At y=-1/2 the polynomial is 1+2x²-c(1+x)(x+1/2).
        p, q, s = 2 - c, -3 * c / 2, 1 - c / 2
        valid = q * q < 4 * p * s
        require(valid == (c < 1), "tested spectral factors")
        ratio = None
        if valid:
            a, b = 2 - c / 2, c / 2 * (Fraction(7, 8) - u / 4 + u * u)
            require(
                a * low > b and (a * low + b) ** 2 > Fraction(9, 5) ** 2 * low,
                "ratio lower check",
            )
            ratio = float(a * low + b) / sqrt(float(low))
        controls.append(
            {
                "coefficient": str(c),
                "valid": valid,
                "at_one": str(p + q + s),
                "ratio": ratio,
            }
        )
    rows = [trial(k) for k in range(7, 17)]
    time = reference()
    print(
        time,
        controls,
        [(v["n"], v["first_row"]) for v in rows],
        max(v["max_scaled_H_Q_error"] for v in rows),
    )
    write(
        "uniform_exit",
        {
            "scope": "Spatially uniform reduced sections, z=r, lag=r exp(-i pi/3), scalar slots zero. Zero-based first section with unsafe intermediate rail. No raw continuation. Rejected spectral factor 1.65 retained.",
            "spectral": controls,
            "averaged_time": time,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
