"""Read and independently replay the locally generated histories. No live sessions."""

import json

import numpy as np

from .encounters import guard, one, trace
from .exterior import medium, persistence
from .inventory import OUT
from .runtime import digest, require
from .stress import trial
from .worlds import audit


def load(p):
    return json.loads((OUT / p).read_text())


def index():
    entries = {}
    for name, rows in [
        ("pairs", load("pairs/runs.json")["rows"]),
        ("modes", load("modes/rows.json")),
        ("passes", load("passes/rows.json")),
    ]:
        for r in rows:
            entries[r["id"]] = (name, r)
    return entries


def read(name, r):
    with np.load(OUT / name / (r["id"] + ".npz"), allow_pickle=False) as f:
        h = np.zeros(tuple(f["shape"]))
        h.ravel()[f["idx"]] = f["values"]
    require(list(map(digest, h)) == r["hashes"], "changed trajectory")
    return h


def viewer(key):
    entries = index()
    if not key:
        return list(entries)
    if key not in entries:
        raise ValueError("unknown run")
    name, r = entries[key]
    h = read(name, r)
    controls = h[0] + h[1] - h[2]
    residual = h[3] - controls

    def sparse(frame):
        idx = np.flatnonzero(frame.any(-1))
        return [idx.tolist(), frame.reshape(-1, frame.shape[-1])[idx].tolist()]

    series = [h[3], controls, residual, h[0], h[1], h[2]]
    return {"meta": r, "frames": [[sparse(x) for x in data] for data in series]}


def validate():
    stats = {}
    cache = {}
    previous = None
    for key, (name, r) in index().items():
        data = read(name, r)
        require(all(guard(u) for u in data), "guard")
        if name == "pairs":
            if key.endswith("_-1_-1_0"):
                cache.clear()
            new, _ = one(
                **{
                    k: r[k]
                    for k in ("case", "buffered", "qa", "qb", "phase", "n", "steps")
                },
                cache=cache,
            )
            require(new == r, key)
        else:
            tag = (r["n"], r["params"])
            if tag != previous:
                csr, st = audit(medium(r["n"], **r["params"]))
                previous = tag
            require(csr.csr_sha256 == r["csr"], key)
            for history in data:
                require(
                    digest(trace(st, history[0], r["ticks"])) == digest(history), key
                )
            stats[key] = {
                "peak": max(r["a"]["error" if name == "passes" else "peak"]),
                "support_equal": all(
                    r[k]["exact_sites" if name == "passes" else "support_equal"]
                    for k in "ab"
                ),
                "core_ticks": persistence(data[0], 0.001),
            }
    print("pair/modes replay passed", flush=True)
    stress = load("stress/runs.json")
    for r in stress:
        check, _ = trial(r["buffered"], r["kind"], r["seed"], r["n"])
        require(dict(split=r["split"], **check) == r, "stress")
    rows = load("pairs/runs.json")["rows"]
    require(len(rows) == 224 and len(stress) == 448 and len(stats) == 10, "incomplete")
    report = {"modes": stats, "stress": len(stress), "pairs": len(rows)}
    (OUT / "verified.json").write_text(json.dumps(report, indent=2))
    print(report)


if __name__ == "__main__":
    validate()
