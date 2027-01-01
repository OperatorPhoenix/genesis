"""Unforced native four-row comparator. All feeder signs, canonical audit unchanged."""

import json
from fractions import Fraction as F
from itertools import product

import numpy as np

from .capacity import C, compile_rows, law, shrink
from .fabric_freeze import ROOT
from .stock_filter import require

OUT = ROOT / "work/geodesic_lab/natural"
FEED = [[(1, 8, (i,))] for i in range(3)]


def majority(a, b):
    return [(1, a, (i,)) for i in range(3)] + [(-1, b, (0, 1, 2))]


def run():
    audit = {}
    for key, row, error in [
        ("oversize", majority(16, 25), "MULT-CAP"),
        ("matched", [(1, 4, (0,)), (-1, 4, (0,))], None),
        ("matched_triple", [(1, 4, (0, 1, 2)), (-1, 4, (0, 1, 2))], None),
        ("combined_nine", [(1, 5, (0,)), (-1, 4, (0,))], "OL2-MULTIPLICITY-SMUGGLING"),
        ("same_sign", [(1, 4, (0,)), (1, 4, (0,))], "OL2-DUPLICATE-TUPLE"),
    ]:
        try:
            _, st = compile_rows([*FEED, row])
        except law.GeodesicConstraintError as e:
            require(error is not None and error in str(e), "audit code")
            audit[key] = str(e)
        else:
            require(
                error is None and st.step(np.array([0.8, 0.8, 0.8, 0.0]))[3] == 0,
                "cancellation",
            )
            audit[key] = "accepted, zero"
    csr, st = compile_rows([*FEED, majority(4, 6)])
    rows = []
    for signs in product((-1, 1), repeat=3):
        state = np.array([0.8 * i for i in signs] + [0.0])
        history = [state.tolist()]
        target = int(np.sign(sum(signs)))
        for _ in range(32):
            state = st.step(state)
            require(np.sign(state[3]) == target and 0 < abs(state[3]) < 0.5, "majority")
            history.append(state.tolist())
        a = F(4, 5)
        predicted = shrink(
            4 * a * sum(signs) - 6 * a**3 * int(np.prod(signs)), C + 12 * a + 6 * a**3
        )
        require(abs(history[1][3] - float(predicted)) < 1e-15, "exact comparison")
        rows.append({"signs": signs, "first": str(predicted), "frames": history})
    rectangle = [r["frames"][1][3] for r in rows if r["signs"][2] == 1]
    require(np.prod(rectangle) < 0 and sum(map(abs, rectangle)) < 2, "odd rectangle")
    doc = {
        "audit": audit,
        "csr": csr.csr_sha256,
        "rows": rows,
        "rectangle": rectangle,
        "score": sum(map(abs, rectangle)),
    }
    (OUT / "majority_margin.json").write_text(json.dumps(doc, indent=2))
    print(
        rectangle,
        doc["score"],
        min(abs(r["frames"][t][3]) for r in rows for t in range(1, 33)),
    )


if __name__ == "__main__":
    run()
