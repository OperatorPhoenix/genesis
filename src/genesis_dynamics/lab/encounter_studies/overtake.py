"""Trial 44176 only. Replay the ten supplied collisions and their reflections."""

import json
from fractions import Fraction

import numpy as np

from ..kernel import ROOT, law
from ..runtime import digest, require
from ..worlds import audit
from .audit import write
from .screen import OUT, m


def rank(rows):
    pivots = {}
    for row in rows:
        a = list(map(Fraction, row))
        for j in range(len(a)):
            v = a[j]
            if not v:
                continue
            if j not in pivots:
                pivots[j] = [q / v for q in a]
                break
            a = [x - v * y for x, y in zip(a, pivots[j])]
    return len(pivots)


def base_terms(rule):
    terms = []
    for shell, bank in enumerate(rule["shells"]):
        for k, row in enumerate(bank):
            for sign, ids in row:
                for side in (-1, 1):
                    offsets = tuple(((i // 4 - shell - 1) * side,) for i in ids)
                    terms.append(
                        law.StencilTerm(sign, 8, offsets, k, tuple(i % 4 for i in ids))
                    )
    return terms


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    src = ROOT / "work/geodesic_mass"
    rule = json.loads((src / "hunt227.json").read_text())[0]["rule"]
    trials = json.loads((src / "survivors.json").read_text())["proofs"]
    require(
        rule["trial"] == 44176 and rule["seed"] == 227 and len(trials) == 10, "source"
    )
    terms = base_terms(rule)
    n = 431
    x = 214
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(terms),
        n_species=4,
        config=law.ArcheConfig.relaxed(n_species=4),
        name="44176",
    )
    require(spec.is_reflection_symmetric(), "reflection")
    csr, st = audit(spec)
    labels = {}
    step = {}
    moving = []
    for c, (seq, dx, _) in enumerate(rule["cycles"]):
        if sum(dx):
            moving.append(c)
        for i, s in enumerate(seq):
            labels[s] = c
            step[s] = (seq[(i + 1) % len(seq)], dx[i])

    def vec(a, b):
        return [int(labels[a] == c) + int(labels[b] == c) for c in moving]

    def rev(s):
        return s // 16 + 16 * (s % 16)

    def tick(z):
        return st.step(z.ravel()).reshape(z.shape)

    rows = []
    logs = []
    for trial in trials:
        l, r, g, a, b, t0, y, u, w, v = trial["input"]
        for reflect in (False, True):
            L = m.seed(l, n, x) * a / m.AMP
            R = m.seed(r, n, x + 2 + g) * b / m.AMP
            if reflect:
                L, R = L[::-1].copy(), R[::-1].copy()
            z = L + R
            history = [z]
            i, j, p, q = x + y, x + w, u, v
            onset = None
            same = []
            errors = []
            for t in range(1, trial["tube"] + 101):
                z, L, R = map(tick, (z, L, R))
                history.append(z)
                if onset is None and abs(z - L - R).max() > 1e-12:
                    onset = t
                if t < t0:
                    continue
                view = z[::-1] if reflect else z
                isolated = L[::-1] if reflect else L
                expected = np.sign(m.seed(p, n, i) + m.seed(q, n, j))
                if t >= trial["tube"]:
                    require(np.array_equal(np.sign(view), expected), "tail")
                    same.append(
                        np.array_equal(np.sign(isolated), np.sign(m.seed(p, n, i)))
                    )
                    errors.append(
                        float(abs(isolated[i : i + 2] - view[i : i + 2]).max())
                    )
                p, di = step[p]
                q, dj = step[q]
                i += di
                j += dj
            h = np.array(history)
            require(not h[:, [0, -1]].any() and onset is not None, "domain")
            il, ir, ol, orr = [rev(s) if reflect else s for s in (l, r, u, v)]
            rows.append([a - b for a, b in zip(vec(il, ir), vec(ol, orr))])
            logs.append(
                {
                    "row": trial["input"],
                    "mirror": reflect,
                    "first": onset,
                    "tube": trial["tube"],
                    "left_matches": all(same),
                    "error_start": errors[0],
                    "error_end": errors[-1],
                    "trace": digest(h),
                }
            )
    odd = [vec(seq[0], rev(seq[0])) for seq, dx, _ in rule["cycles"] if sum(dx)]
    require(
        len(moving) == 12
        and rank(rows) == 11
        and rank(rows + odd) == 12
        and all(sum(r) == 0 for r in rows),
        "rank",
    )
    require(logs[0]["left_matches"], "slow")
    write(
        "overtake",
        {
            "csr": csr.csr_sha256,
            "rule": rule,
            "logs": logs,
            "labels": moving,
            "rows": rows,
            "rank": rank(rows),
            "odd_rank": rank(rows + odd),
        },
    )
    print(logs[0], sum(r["left_matches"] for r in logs))


if __name__ == "__main__":
    main()
