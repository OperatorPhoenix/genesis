"""Finite coarse-key challenges. Full-state mergers only at stated dynamics."""

import json

import numpy as np

from .carry_blind import exact
from .fibers import History, test_fibers
from .guide import OUT, bits, require, step, write


def carry():
    rows = json.loads((OUT / "carry_reserved_inputs.json").read_text())["cases"]
    cases = []
    for row in rows:
        i, j = row["sites"]
        for sign in (1, -1):
            z = np.full((2, 128), 0, object)
            z[:, i], z[:, j] = row["xy_numerators"]
            z[:, j] *= sign
            key = tuple(exact(z, 1000).flat)
            later = []
            for t in range(1, row["horizon"] + 1):
                x, y = np.roll(z[0], 1), np.roll(z[1], -1)
                z = np.stack((3 * x - 4 * y, 4 * x + 3 * y))
                later.append((t, tuple((z * z).sum(axis=0))))
            cases.append(
                History(
                    f"{row['id']}/{sign}",
                    ("carry12", "tick", "free exact power"),
                    key,
                    tuple(later),
                )
            )
    result = test_fibers(cases)
    ref = json.loads((OUT / "carry_blind.json").read_text())
    require(
        [q[2] for q in result["splits"]] == [q["first"] for q in ref["rows"]],
        "phase time",
    )
    return result


def fabric():
    forecasts = json.loads((OUT / "fabric_frozen.json").read_text())["rows"]
    native = json.loads((OUT / "fabric_blind.json").read_text())["rows"]
    cases = []
    for row in native:
        require(not row["misses"], "native sign equality")
        ident = row["id"]
        signs = forecasts[ident]["sign"]
        cases.append(
            History(
                f"{ident}/{row['noisy']}",
                ("fabric4", "generation", "native strobe sign"),
                bits(signs[0]),
                tuple((t, bits(q)) for t, q in enumerate(signs) if t),
            )
        )
    result = test_fibers(cases)
    require(result["pairs"] == 24 and not result["splits"], "sign control")
    return result


def merge():
    ref = json.loads((OUT / "fabric_charge.json").read_text())
    source = bits(json.loads((OUT / "plane.json").read_text())["worlds"][1][70])
    cases = []
    for i, q in enumerate(
        [source] + [source ^ bits([site]) for site, _ in ref["merges"]]
    ):
        after = step(q)
        # Entire finite defect set, hence the entire shell state against the fixed vacuum.
        cases.append(
            History(
                str(i),
                ("fabric4", "generation", "exact sign shell"),
                q,
                ((1, after.bit_count()),),
                ((1, after),),
                q.bit_count(),
            )
        )
    result = test_fibers(cases)
    require(len(result["reverse"]) >= 6 and result["status"] == "untested", "merge")
    return result


if __name__ == "__main__":
    results = {"carry": carry(), "fabric": fabric(), "merge": merge()}
    print([(k, q["status"], q["pairs"], len(q["reverse"])) for k, q in results.items()])
    write("fiber_checks", results)
