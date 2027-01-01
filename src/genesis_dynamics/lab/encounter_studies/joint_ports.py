"""Joint setting access at c. Equal shared-sign mixture for every setting."""

import json
from fractions import Fraction as F
from itertools import product

import numpy as np

from .capacity import C, T, compile_rows, law
from .sign_gate import MODES, OUT, L, require


def rows(toggle):
    inputs = [[(1, 8, (i,))] for i in range(2)]
    if toggle:
        return [[(1, 7, (i,)), (1, 6, (i, i, i))] for i in range(2)] + [
            MODES["toggle"],
            [(1, 8, (3,))],
        ]
    return inputs + [
        [(1, 2, (2,)), (1, 4, (0, 2)), (1, 4, (1, 2)), (-1, 8, (0, 1, 2))],
        [(1, 4, (3,)), (1, 2, (3, 3, 3)), (-1, 2, (3, 3, 3))],
    ]


def panel(toggle):
    terms = rows(toggle)
    csr, step = compile_rows(terms)
    magnitude = L if toggle else F(1, 2)
    port = 4 / (C + 8) - T
    results = []
    for a, b, s in product((-1, 1), repeat=3):
        exact = [a * magnitude, b * magnitude, F(s), F(s)]
        z = np.array(exact, dtype=float)
        record = {"input": [a, b, s], "raw": [z.tolist()], "exact_signs": []}
        gate = -1 if a == b == -1 else 1
        for t in range(1, 9):
            exact = law.step_exact_fraction(csr, exact)
            z = step.step(z)
            if t == 1:
                record["exact_first"] = list(map(str, exact))
                if not toggle:
                    require(exact[2:] == [gate * s * port, s * port], "raw ports")
            record["raw"].append(z.tolist())
            record["exact_signs"].append([int(x > 0) - int(x < 0) for x in exact])
            require(abs(np.array(exact, dtype=float) - z).max() < 2e-15, "native")
            require(np.array_equal(np.sign(z), record["exact_signs"][-1]), "sign")
        results.append(record)
    joint = np.array([r["raw"] for r in results]).reshape(4, 2, 9, 4)
    marginals = np.sort(joint[:, :, :, 2:], axis=1)
    independent = (marginals == marginals[:1]).all(axis=(0, 1))
    corr = np.sign(joint[:, :, :, 2] * joint[:, :, :, 3]).mean(1)
    score = np.array([-1, 1, 1, 1]) @ corr
    require(score[1] == 4 and independent[:, 1].all(), "sign read")
    if toggle:
        require(np.array_equal(score, [2, 4, 2, 4, 2, 4, 2, 4, 2]), "toggle")
    else:
        require(independent[1].all(), "first marginal")
    return {
        "csr": csr.csr_sha256,
        "terms": terms,
        "cases": results,
        "raw_marginal_match": independent.tolist(),
        "correlations": corr.tolist(),
        "score": score.tolist(),
    }


def run():
    doc = {
        "order": ["--", "-+", "+-", "++"],
        "joint": panel(False),
        "toggle": panel(True),
    }
    (OUT / "joint_ports.json").write_text(json.dumps(doc, indent=2))
    for key in ("joint", "toggle"):
        print(
            key,
            doc[key]["score"],
            doc[key]["raw_marginal_match"],
            doc[key]["cases"][0]["exact_first"],
        )


if __name__ == "__main__":
    run()
