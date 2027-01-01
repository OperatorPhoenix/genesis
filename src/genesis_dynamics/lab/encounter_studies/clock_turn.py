"""Offset holdout. Fixed physical horizon 7.5, observation at .75."""

import hashlib
import json
from math import acos, atanh, cos, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp

from .clock_packet import OUT, medium, ray, require
from .fabric_freeze import ROOT

START = -0.25
CUT = 0.75
END = 7.5


def pulse(m, q, w, L):
    j = np.arange(-9 * L, 9 * L)
    x = j / L
    s, u, _ = medium(x, m)
    si, ui, _ = medium(START, m)
    # Positive-frequency eigenvector on the launch coin.
    axis = np.array([si * np.exp(1j * q), ui * np.exp(-1j * q) - np.exp(-1j * w)])
    z = axis[:, None] * np.exp(1j * q * j - (j - START * L) ** 2 / (4 * L))
    z /= np.linalg.norm(z)
    records = []
    for tick in range(int(END * L) + 1):
        power = abs(z[0]) ** 2 + abs(z[1]) ** 2
        require(abs(power.sum() - 1) < 1e-11, "norm")
        if tick % 4 == 0:
            records.append(
                [
                    tick / L,
                    float(x @ power),
                    float(power[j > int(CUT * L)].sum()),
                    float(power[x > 1.5].sum()),
                    float(power[x < START].sum()),
                ]
            )
        if tick == int(END * L):
            break
        a, b = np.roll(z[0], 1), np.roll(z[1], -1)
        z = np.array([u * a - s * b, s * a + u * b])
    return {
        "furthest_mean": max(records, key=lambda v: v[1]),
        "most_across": max(records, key=lambda v: v[2]),
        "end": records[-1],
        "samples": records[:: L // 16],
    }


def run():
    pin = hashlib.sha256(
        (ROOT / "work/geodesic_correspondence/clockmetric/plan.txt").read_bytes()
    ).hexdigest()
    require(
        pin == "e242e28923d187085c3d27f1e1f39d679cb0c33b8b5afa08e19e579c5aa2d79f",
        "plan",
    )
    rows = []

    def cut(t, z):
        return z[0] - CUT

    def turn(t, z):
        return z[1] - pi

    for m in (1.0, 0.65):
        for delta in (0.0, 0.4, 0.85):
            w = pi / 2 + delta
            q = acos(-sin(delta) / medium(START, m)[1])

            def flow(t, z, m=m):
                return ray(t, z, m)

            sol = solve_ivp(
                flow,
                [0, END],
                [START, q],
                events=(cut, turn),
                method="DOP853",
                rtol=2e-12,
                atol=1e-14,
                max_step=0.05,
            )
            crossings, turns = [a.tolist() for a in sol.t_events]
            arg = (cos(delta) / m - 0.55) / 0.17
            limit = atanh(arg) if abs(arg) < 1 else None
            travel = quad(
                lambda x, m=m, delta=delta: (
                    1 / sqrt(1 - (medium(x, m)[0] / cos(delta)) ** 2)
                ),
                START,
                CUT,
                epsabs=1e-12,
                epsrel=1e-12,
            )[0]
            require(sol.success and abs(travel - crossings[0]) < 1e-9, "travel")
            actual = float(sol.y_events[1][0, 0]) if turns else None
            require(
                (actual == limit if limit is None else abs(actual - limit) < 1e-9),
                "turn",
            )
            packets = {L: pulse(m, q, w, L) for L in (128, 256)}
            rows.append(
                {
                    "m": m,
                    "delta": delta,
                    "q": q,
                    "travel": travel,
                    "crossings": crossings,
                    "turns": turns,
                    "turn_x": actual,
                    "end": sol.y[:, -1].tolist(),
                    "packets": packets,
                }
            )
            print(
                m,
                delta,
                crossings,
                turns,
                actual,
                packets[256]["most_across"],
                packets[256]["end"],
            )
    doc = {
        "plan": pin,
        "columns": [
            "time",
            "mean_x",
            "power_right_of_cut",
            "power_right_of_1.5",
            "power_left_of_start",
        ],
        "rows": rows,
        "checks": {
            "slower": rows[1]["travel"] > rows[0]["travel"],
            "turn_before_cut": rows[2]["turn_x"] < CUT,
            "lighter_transmits": bool(rows[5]["crossings"]) and not rows[5]["turns"],
        },
    }
    (OUT / "clock_turn.json").write_text(json.dumps(doc, indent=2))


if __name__ == "__main__":
    run()
