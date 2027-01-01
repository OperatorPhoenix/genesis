"""Forward predictions for the pre-caustic positive dispersion branch only."""

import hashlib
import json

from mpmath import mp

from .fabric_freeze import ROOT
from .sign_gate import OUT, require


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/clockratio/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "67e9ccd98a67697947d78910b373ce23bfcfe134f3082a5e7fedb8266298b0ea",
        "plan",
    )
    with mp.workdps(75):
        m = mp.mpf
        zero = m(0)
        historical = mp.atan(m(4) / 3)
        cases = [
            (zero, historical),
            (historical, historical),
            (m(".2"), m(".6")),
            (m(".6"), historical),
            (zero, m(".01")),
        ]
        beta = m(".338")
        target = mp.sqrt(1 - beta**2)

        def fmt(x):
            return mp.nstr(x, 30)

        def root(t, v):
            return mp.sqrt(1 - (v / mp.cos(t)) ** 2)

        def phase(t, v):
            if not t:
                return zero
            q = mp.asin(mp.tan(t) * v / mp.sqrt(1 - v * v))
            omega = mp.acos(mp.cos(t) * mp.cos(q))
            return omega - v * q

        def clock(v):
            return (
                (phase(b, v) - phase(a, v)) / (b - a)
                if b > a
                else mp.diff(lambda t: phase(t, v), b)
            )

        records = []
        for a, b in cases:
            x, y = mp.tan(a), mp.tan(b)
            A = (y - x) / (b - a) if b > a else 1 + y * y
            B = A * (1 + (x * x + x * y + y * y) / 3)
            u0 = 1 / mp.sqrt(A)
            ratio = B / A**2
            record = {
                "interval": [fmt(a), fmt(b)],
                "sec2": fmt(A),
                "sec4": fmt(B),
                "quartic": fmt(ratio),
                "u0": fmt(u0),
                "predictions": {},
            }
            for label, u in (("lattice", m(1)), ("band", m(".6")), ("curvature", u0)):
                v = u * beta
                require(v < mp.cos(b), "branch")
                value = clock(v)
                average = (
                    mp.quad(lambda t, v=v: root(t, v), [a, b]) / (b - a)
                    if b > a
                    else root(b, v)
                )
                derivative = mp.diff(lambda t, v=v: phase(t, v), b)
                delta = value / target - 1
                gap = phase(b, v) - phase(a, v)
                absolute = phase(b, v) / b
                require(
                    abs(value - average) < m("1e-60")
                    and abs(derivative - root(b, v)) < m("1e-60"),
                    "phase check",
                )
                require(
                    abs(mp.diff(clock, 0, 2) + A) < m("1e-60")
                    and abs(mp.diff(clock, 0, 4) + 3 * B) < m("1e-60"),
                    "curvature",
                )
                if label == "curvature":
                    require(delta < 0 if b > a else abs(delta) < m("1e-60"), "Jensen")
                pred = {
                    "u": u,
                    "v": v,
                    "phase_a": phase(a, v),
                    "phase_b": phase(b, v),
                    "difference": gap,
                    "absolute_ratio": absolute,
                    "transition": value,
                    "absolute_minus_transition": absolute - value,
                    "doppler": delta,
                    "derivative_error": abs(derivative - root(b, v)),
                    "average_error": abs(value - average),
                }
                for h in (m(".01"), m(".0001"), m(".000001")):
                    pred["backward_error_" + str(h)] = (
                        phase(b, v) - phase(b - h, v)
                    ) / h - derivative
                record["predictions"][label] = {k: fmt(z) for k, z in pred.items()}
            records.append(record)
            print(
                *[fmt(z)[:15] for z in (a, b, u0, ratio)],
                [
                    (k, float(r["doppler"]), float(r["transition"]))
                    for k, r in record["predictions"].items()
                ],
            )
        doc = {
            "plan": pin,
            "beta": fmt(beta),
            "reference": fmt(target),
            "cases": records,
        }
        (OUT / "clock_ratios.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
