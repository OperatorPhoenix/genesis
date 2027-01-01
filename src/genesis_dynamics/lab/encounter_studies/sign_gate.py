"""Autonomous three-row sign maps. Separate sign and full-state returns."""

import json
from fractions import Fraction as F
from itertools import product

import numpy as np

from .capacity import C, T, compile_rows
from .fabric_freeze import ROOT
from .stock_filter import require

OUT = ROOT / "work/geodesic_lab/natural"
L, U = F(".874"), F(".875")
MODES = {
    "toggle": [(1, 6, (2,)), (1, 7, (0, 2)), (1, 7, (1, 2)), (-1, 8, (0, 1, 2))],
    "overwrite": [(1, 8, (0, 0)), (1, 7, (0,)), (1, 7, (1,)), (-1, 8, (0, 1))],
}


def control(x):
    v = 7 * x + 6 * x**3
    return v / (C + v) - T


def boxes(mode):
    require(L < control(L) < control(U) < U, "feeder interval")
    values = []
    for i, j in product((-1, 1), repeat=2):
        toggle = mode == "toggle"
        terms = [
            (1, F(6), F(6)) if toggle else (1, 8 * L * L, 8 * U * U),
            (i, 7 * L, 7 * U),
            (j, 7 * L, 7 * U),
            (-i * j, 8 * L * L, 8 * U * U),
        ]
        orientation = -1 if i == j == -1 else 1
        num = sum(lo if orientation * sign == 1 else -hi for sign, lo, hi in terms)
        den = sum(hi for _, _, hi in terms)
        # With positive oriented numerator, z*num/(C+z*den) increases in |c|=z.
        z = F(".43") if toggle else F(1)
        values.append(z * num / (C + z * den) - T)
    require(
        min(values) > (F(".43") if mode == "toggle" else F(".47")), "uniform contrast"
    )
    return values


def run():
    doc = {}
    for mode, terms in MODES.items():
        bounds = boxes(mode)
        csr, step = compile_rows(
            [[(1, 7, (i,)), (1, 6, (i, i, i))] for i in (0, 1)] + [terms]
        )
        rows = []
        for signs in product((-1, 1), repeat=3):
            for a, b, c in product(
                (float(L), float(U)), (float(L), float(U)), (0.43, 1.0)
            ):
                z = np.array(signs) * [a, b, c]
                hist = [z.copy()]
                gate = -1 if signs[0] == signs[1] == -1 else 1
                s = signs[2]
                for _ in range(64):
                    z = step.step(z)
                    s = s * gate if mode == "toggle" else gate
                    require(np.array_equal(np.sign(z), [*signs[:2], s]), "sign")
                    require(
                        abs(z[2]) > float(min(bounds)) - 1e-14
                        and np.all((abs(z[:2]) >= float(L)) & (abs(z[:2]) <= float(U))),
                        "box",
                    )
                    hist.append(z.copy())
                rows.append(np.array(hist))
        states = np.array(rows)
        count = len(np.unique(np.sign(states[:, 1]), axis=0))
        require(count == (8 if mode == "toggle" else 4), "image")
        print(
            mode,
            count,
            float(min(bounds)),
            abs(states[:, 1:, 2]).min(),
            abs(states[:, 2] - states[:, 0]).max(),
            abs(states[:, -1] - states[:, -3]).max(),
        )
        doc[mode] = {
            "csr": csr.csr_sha256,
            "bound": [str(x) for x in bounds],
            "distinct": count,
            "frames": states.tolist(),
        }
    (OUT / "sign_gate.json").write_text(json.dumps(doc))


if __name__ == "__main__":
    run()
