"""Matched four-history experiments. A guard band certifies each retained prefix."""

import json
from functools import lru_cache
from itertools import product

import numpy as np

from .architecture import clock_seed, clock_spec
from .clock_trials import locate
from .inventory import OUT
from .kernel import PIN
from .runtime import digest, require, winding
from .worlds import audit

# top left relative to center, heading. No subsequent steering.
CASES = {
    "head": ((0, -5, 1), (0, 5, 3)),
    "glance": ((0, -5, 1), (1, 5, 3)),
    "near": ((0, -5, 1), (2, 5, 3)),
    "parallel": ((-2, -5, 1), (1, -5, 1)),
    "adjacent": ((-1, -5, 1), (1, -5, 1)),
    "cross": ((0, -5, 1), (-5, 0, 2)),
    "still": ((0, -7, 1), (0, 0, 0)),
}


@lru_cache(4)
def board(buffered, n):
    return audit(clock_spec(buffered, n=n))


def place(n, b, position, q, k):
    y, x, h = position
    z = clock_seed(h, q, b, n)
    p, _ = locate(z)
    z = np.roll(z, (n // 2 + y - p[0], n // 2 + x - p[1]), (0, 1))
    for _ in range(k):
        z = z.reshape(n, n, -1, 2)[..., [1, 0]].reshape(z.shape)
        z[..., ::2] *= -1
    return z


def trace(st, z, ticks):
    out = [z]
    for _ in range(ticks):
        out.append(st.step(out[-1].ravel()).reshape(z.shape))
    return np.array(out)


def support(z):
    return np.any(z != 0, axis=-1)


def guard(z):
    # Largest source offset is two. Reject a read across the seam from any live site.
    return not (z[..., [0, 1, -2, -1], :, :].any() or z[..., [0, 1, -2, -1], :].any())


def witness(st, a, b, row):
    lo, hi = map(int, st.csr.row_off[row : row + 2])
    terms = []
    for i in range(lo, hi):
        ids = [int(st.j0[i]), int(st.j1[i]), int(st.j2[i])]
        require(min(ids) >= 0, "cubic inputs required")
        values = [float(np.prod(u[ids])) for u in (a, b, a + b)]
        mixed = any(
            all((a, b)[j][i] != 0 for j, i in zip(choice, ids))
            for choice in product((0, 1), repeat=3)
            if len(set(choice)) > 1
        )
        if any(values) or mixed:
            terms.append(
                {
                    "ids": ids,
                    "mixed": bool(mixed),
                    "sign": int(np.sign(st.sm_f64[i])),
                    "m": int(st.m_f64[i]),
                    "products": values,
                }
            )

    def sums(j):
        return [
            sum(t["m"] * t["sign"] * t["products"][j] for t in terms),
            sum(t["m"] * abs(t["products"][j]) for t in terms),
        ]

    s = [sums(i) for i in range(3)]
    return {
        "row": int(row),
        "signal_load": s,
        "terms": terms,
        "shared": bool(s[0][1] and s[1][1]),
        "mixed": any(t["mixed"] for t in terms),
    }


def classify(z, a, b, v):
    # Compare exact state first, no fitting or segmentation.
    r = z - (a + b - v)
    diff = abs(r).max(axis=(1, 2, 3))
    changed = np.flatnonzero(diff)
    return diff, int(changed[0]) if len(changed) else None


def one(case, buffered, qa, qb, phase, n=40, steps=12, cache=None):
    key = f"{int(buffered)}_{case}_{qa}_{qb}_{phase}"
    csr, st = board(buffered, n)
    ticks = steps * (1 + int(buffered))
    cache = {} if cache is None else cache

    def control(p, q, k):
        tag = (buffered, n, ticks, p, q, k)
        if tag not in cache:
            z = (
                place(n, buffered, p, q, k)
                if p
                else np.zeros((n, n, 4 if buffered else 2))
            )
            cache[tag] = trace(st, z, ticks)
            if p:
                pos, _ = locate(z)
                dy, dx = [(0, 0), (0, 1), (1, 0), (0, -1), (-1, 0)][p[-1]]
                for t, u in enumerate(cache[tag]):
                    xy, w = locate(u)
                    j = t // (1 + int(buffered))
                    require(
                        xy == (pos[0] + j * dy, pos[1] + j * dx) and winding(w) == q,
                        "isolate mismatch",
                    )
        return cache[tag]

    pa, pb = CASES[case]
    a, b, v = control(pa, qa, 0), control(pb, qb, phase), control(None, 0, 0)
    require(not v.any() and not (support(a[0]) & support(b[0])).any(), "bad controls")
    z = trace(st, a[0] + b[0], ticks)
    histories = (a, b, v, z)
    require(all(np.isfinite(u).all() for u in histories), "nonfinite")
    safe = next(
        (i for i in range(ticks + 1) if not all(guard(u[i]) for u in histories)),
        ticks + 1,
    )
    histories = tuple(u[:safe] for u in histories)
    a, b, v, z = histories
    diff, first = classify(z, a, b, v)
    overlap = np.flatnonzero((support(a) & support(b)).any((1, 2)))
    details = []
    if first is not None:
        for row in np.flatnonzero((z[first] != (a[first] + b[first])).ravel()):
            details.append(witness(st, a[first - 1].ravel(), b[first - 1].ravel(), row))
    active = support(z).sum((1, 2))
    last = (
        "guard"
        if safe <= ticks
        else "vacuum"
        if not active[-1]
        else "additive"
        if first is None
        else "rejoined"
        if diff[-1] == 0
        else "unclassified"
    )
    obs = locate(z[-1])
    result = {
        "id": key,
        "case": case,
        "buffered": buffered,
        "qa": qa,
        "qb": qb,
        "phase": phase,
        "n": n,
        "steps": steps,
        "csr": csr.csr_sha256,
        "first": first,
        "first_isolate_overlap": int(overlap[0]) if len(overlap) else None,
        "receivers": details,
        "peak_residual": diff.tolist(),
        "sites": active.tolist(),
        "end": last,
        "last_q": winding(obs[1]) if obs else None,
        "hashes": list(map(digest, histories)),
        "last_tick": safe - 1,
    }
    return result, histories


def save(folder, row, arrays):
    # Lossless sparse states, including all debris and relay coordinates.
    data = np.array(arrays)
    idx = np.flatnonzero(data.view(np.uint64))
    np.savez_compressed(
        folder / (row["id"] + ".npz"),
        shape=data.shape,
        idx=idx,
        values=data.ravel()[idx],
    )


def replay(folder, key):
    row = next(
        x
        for x in json.loads((folder / "runs.json").read_text())["rows"]
        if x["id"] == key
    )
    with np.load(folder / (key + ".npz"), allow_pickle=False) as f:
        data = np.zeros(tuple(f["shape"]))
        data.ravel()[f["idx"]] = f["values"]
    require(list(map(digest, data)) == row["hashes"], "archive mismatch")
    new, _ = one(
        **{k: row[k] for k in ("case", "buffered", "qa", "qb", "phase", "n", "steps")}
    )
    require(new == row, "replay mismatch")
    return data


def run(folder):
    folder.mkdir(parents=True, exist_ok=True)
    from .encounter_studies.outcomes import roller

    reports = {}
    rows = []
    failures = []
    for buf in (False, True):
        for case in CASES:
            cache = {}
            for qa, qb, k in product((-1, 1), (-1, 1), range(4)):
                try:
                    row, h = one(case, buf, qa, qb, k, cache=cache)
                    save(folder, row, h)
                    rows.append(row)
                    reports[row["id"]] = roller(row, h)
                except (ValueError, TypeError) as e:
                    failures.append([buf, case, qa, qb, k, str(e)])
            print(buf, case, len(rows), failures[-1:], flush=True)
            (folder / "runs.json").write_text(
                json.dumps({"pin": PIN, "rows": rows, "failures": failures})
            )
    (folder / "outcomes.json").write_text(
        json.dumps(dict(reports=reports, failures=failures))
    )
    require(not failures, "failed runs")


if __name__ == "__main__":
    run(OUT / "pairs")
