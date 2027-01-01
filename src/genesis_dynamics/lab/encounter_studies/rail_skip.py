"""High precision uniform reduction with an explicitly approximate interior skip."""

import mpmath as mp
import numpy as np

from .rail_flight import Scalar, require, write


def flights(m, offset, places, settle, count):
    with mp.workdps(places):
        model = Scalar(mp.mpf)
        v = model.A / (m - mp.mpf(offset))
        n = m
        f = m * v
        initial = v
        events = []
        for i in range(count):
            side = (-1) ** i
            speed = side * v
            x = ((0, f), (0, f - v), (0, 0), (0, 0))
            phase = (side * f - model.A) / speed
            require(-1e-20 <= phase <= 1 + 1e-20, "arrival")
            for _ in range(settle):
                x, _ = model.step(x)
            v = x[0][1] - x[1][1]
            f = x[0][1]
            residual = max(abs(u[0]) for u in x)
            require(
                side * v < 0 and abs(f) < model.A and residual < mp.mpf("1e-95"),
                "settled interior",
            )
            jump = int(mp.ceil((-side * model.A - f) / v))
            require(jump > 1, "isolated impacts")
            events.append(
                {
                    "n": n,
                    "phase": phase,
                    "incoming": speed,
                    "outgoing": abs(v),
                    "gain": abs(v) / speed,
                    "mean_tail": residual,
                    "next_skip": jump,
                }
            )
            # Drop only residual mean errors. With ideal means, affine drift is
            # exact up to the first overshoot. These are not certified times.
            n += settle + jump
            f += jump * v
        return initial, events


def curve():
    model = Scalar()
    v = 1e-8

    def sample(a):
        f = model.A + a * v
        x = ((0, f), (0, f - v), (0, 0), (0, 0))
        for _ in range(8):
            x, _ = model.step(x)
        return (x[1][1] - x[0][1]) / v

    y = np.array([sample(i / 20000) for i in range(20001)])

    def integral(x):
        return np.mean((x[:-1] + x[1:]) / 2)

    return {
        "v": v,
        "intervals": 20000,
        "minimum": y.min(),
        "maximum": y.max(),
        "log_gain": integral(np.log(y)),
        "inverse": integral(1 / y),
        "inverse_square": integral(1 / y**2),
    }


def main():
    rows = []
    for m, count in ((54545455, 12), (54545, 12), (545, 12)):
        for offset in ("0.125", "0.30", "0.40", "0.75"):
            _, a = flights(m, offset, 145, 28, count)
            initial, b = flights(m, offset, 190, 36, count)
            gap = max(abs(u["phase"] - v["phase"]) for u, v in zip(a, b, strict=True))
            diff = max(abs(u["n"] - v["n"]) for u, v in zip(a, b, strict=True))
            _, c = flights(m, offset, 240, 44, count)
            final_gap = max(
                abs(u["phase"] - v["phase"]) for u, v in zip(b, c, strict=True)
            )
            final_diff = max(abs(u["n"] - v["n"]) for u, v in zip(b, c, strict=True))
            print(
                m,
                offset,
                float(initial),
                float(b[-1]["outgoing"] / initial),
                float(gap),
                diff,
                flush=True,
            )
            rows.append(
                {
                    "m": m,
                    "offset": offset,
                    "v": float(initial),
                    "max_phase_difference": float(gap),
                    "max_index_difference": diff,
                    "fine_phase_difference": float(final_gap),
                    "fine_index_difference": final_diff,
                    "events": [
                        {
                            k: val if isinstance(val, int) else float(val)
                            for k, val in row.items()
                        }
                        for row in b
                    ],
                }
            )
    summary = curve()
    print(summary)
    write(
        "rail_skip",
        {
            "scope": "Reduced uniform carrier-free law only. F=0 G=-v with v=A/(m-offset). Numerical affine skips drop settled mean tails. Compare 145 vs 190 digits and 28 vs 36 steps. Fine check 190 vs 240 and 36 vs 44 steps. Stored events use 190 digits. No rigorous error, probability or indefinite survival conclusion.",
            "rows": rows,
            "grid": summary,
        },
    )


if __name__ == "__main__":
    main()
