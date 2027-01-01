"""Independent two-input history tests. All substitutions are at tick three only."""

from itertools import combinations, product

import numpy as np

from ..runtime import digest, require
from .audit import write
from .screen import CHOSEN, OUT, glyphs, m, run, start
from .witness import ends

N, X = 481, 230
TIMES = (8, 9, 12, 16, 24, 48, 100, 160, 183, 208)
LABELS = ("00", "01", "10", "11")
MASKS = 1 - 2 * ((np.array([27, 177])[:, None] >> np.arange(8)) & 1)


def incoming(a, b):
    z = start("none", N, X, 89) * (a / m.AMP) + start("none", N, X + 5, 108) * (
        b / m.AMP
    )
    return run(CHOSEN, z, 3)[3]


def outputs(z, t):
    return np.array([z[x : x + 2, :4].ravel() for x, _ in ends(X, t)])


def measure(z, last):
    h = run(CHOSEN, z, last - 3)
    require(not h[:, :10].any() and not h[:, -10:].any(), "edge")
    obs = {}
    for t in TIMES:
        if t > last:
            break
        p = outputs(h[t - 3], t)
        obs[t] = {
            "aligned": (p * MASKS).mean(1).tolist(),
            "raw": p.mean(1).tolist(),
            "strong": bool((p * MASKS > 0.5).all()),
            "sites": list(glyphs(h[t - 3])),
        }
    return obs, h


def slopes(obs, da, db):
    result = {}
    for t in obs[0]:
        by = {}
        for key in ("aligned", "raw"):
            a, b, c, d = [np.array(r[t][key]) for r in obs]
            mat = np.column_stack(
                (((c - a) + (d - b)) / (2 * da), ((b - a) + (d - c)) / (2 * db))
            )
            sv = np.linalg.svd(mat, compute_uv=False)
            by[key] = {
                "j": mat.tolist(),
                "det": float(np.linalg.det(mat)),
                "sv": sv.tolist(),
                "interaction": (d - c - b + a).tolist(),
            }
        result[t] = by
    return result


def rectangle(aa, bb, full):
    states = [incoming(a, b) for a, b in product(aa, bb)]
    bank = {}
    ref = incoming(m.AMP, 0.56)
    for mode in ("host", "fixed", "clear") if full else ("host",):
        records = {}
        rows = {}
        for i, j in product(range(4), repeat=2):
            if i != j and not full:
                continue
            z = states[i].copy()
            z[X + 2, :4] = states[j][X + 2, :4]
            if mode == "clear":
                z[:, 4:] = 0
            if mode == "fixed":
                z[:, 4:] = ref[:, 4:]
            key = LABELS[i] + "/" + LABELS[j]
            data, h = measure(z, 208 if full else 100)
            records[key] = {
                "obs": data,
                "hash": digest(h),
                "contact": z[X + 1 : X + 4, :4].tolist(),
            }
            if i == j:
                rows[i] = h
        merges = []
        if full:
            for i, j in combinations(range(4), 2):
                pair = {}
                for name, sl in [
                    ("matter", np.s_[:, :4]),
                    ("full", np.s_[:, :]),
                    ("shared", np.s_[X + 2, :4]),
                ]:
                    eq = (
                        (rows[i][(slice(None), *sl)] == rows[j][(slice(None), *sl)])
                        .reshape(len(rows[i]), -1)
                        .all(1)
                    )
                    pair[name] = next((k + 3 for k, v in enumerate(eq) if v), None)
                pair["shared_channels_at3"] = np.flatnonzero(
                    states[i][X + 2, :4] == states[j][X + 2, :4]
                ).tolist()
                merges.append([LABELS[i], LABELS[j], pair])

        def jac(keys, records=records):
            return slopes(
                [records[k]["obs"] for k in keys], aa[1] - aa[0], bb[1] - bb[0]
            )

        cases = {"joint": jac([k + "/" + k for k in LABELS])}
        if full:
            for k in LABELS:
                cases["outer_fixed_" + k] = jac([k + "/" + j for j in LABELS])
                cases["shared_fixed_" + k] = jac([j + "/" + k for j in LABELS])
        unique = len({np.array(r["contact"]).tobytes() for r in records.values()})
        bank[mode] = {
            "records": records,
            "merges": merges,
            "cases": cases,
            "distinct_contacts": unique,
        }
    return {"aa": aa, "bb": bb, "modes": bank}


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    data = rectangle([0.87, 0.89], [0.558, 0.562], True)
    for mode in data["modes"].values():
        require(
            mode["distinct_contacts"] == 16
            and all(
                r["strong"]
                for row in mode["records"].values()
                for r in row["obs"].values()
            ),
            "rectangle",
        )
    write("rectangle", data)
    checks = []
    for e in (0.001, 0.0001, 0.00001, 0.000001):
        out = rectangle([m.AMP - e, m.AMP + e], [0.56 - e, 0.56 + e], False)
        checks.append(out)
        print(
            e,
            [
                (t, r["aligned"]["det"], r["raw"]["det"])
                for t, r in out["modes"]["host"]["cases"]["joint"].items()
            ],
            flush=True,
        )
    d = [row["modes"]["host"]["cases"]["joint"][8]["aligned"]["det"] for row in checks]
    require(abs(d[-1] - d[-2]) < 1e-8 and d[-1] < -0.002, "local determinant")
    write("rectangle_steps", checks)


if __name__ == "__main__":
    main()
