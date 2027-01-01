"""First path lengths vs exact-tick masks and finite extinction, no fitted law."""

import json
from math import ceil, log2

import numpy as np

from .capacity import C, T, compile_rows
from .fabric_freeze import ROOT, pinned
from .stock_filter import require
from .subhalf import BASE

OUT = ROOT / "work/geodesic_lab/natural"
PLAN = (
    (64, 12),
    (256, 12),
    (1024, 12),
    (4096, 12),
    (16384, 8),
    (65536, 6),
    (262144, 4),
    (1048576, 2),
)
STOP = 96


def median(hist):
    return int(np.searchsorted(np.cumsum(hist), (sum(hist) + 1) // 2))


def reach(row):
    ids = row["sinks"][0]["sites"]
    n = len(ids)
    cap = ceil(2 * log2(row["n"]))
    idx = {j: i for i, j in enumerate(ids)}
    pairs = [tuple(idx[k] for k in row["parent"][j]) for j in ids]
    # Each column is a separate single-zero experiment, each row a receiver.
    masks = [1 << i for i in range(n)]
    seen = masks.copy()
    pulse = masks.copy()
    depth = (row["n"].bit_length() - 1) // 2
    sign_at = []
    erasure_at = []
    first_half = [None] * n

    def by_source(mask):
        packed = b"".join(v.to_bytes((n + 7) // 8, "little") for v in mask)
        return (
            np.unpackbits(
                np.frombuffer(packed, dtype=np.uint8).reshape(n, -1),
                axis=1,
                bitorder="little",
            )[:, :n]
            .sum(0)
            .tolist()
        )

    first = [n]
    counts = [n]
    at = None
    for t in range(1, STOP + 1):
        masks = [masks[a] | masks[b] for a, b in pairs]
        pulse = [pulse[a] ^ pulse[b] for a, b in pairs]
        if t == depth:
            sign_at = [m.bit_count() for m in pulse]
            erasure_at = [m.bit_count() for m in masks]
            require(
                all((x & y) == x for x, y in zip(pulse, masks, strict=True)), "subset"
            )
            sign_sources = by_source(pulse)
            erase_sources = by_source(masks)
        for i, val in enumerate(by_source(masks)):
            if first_half[i] is None and val * 2 >= n:
                first_half[i] = t
        counts.append(sum(m.bit_count() for m in masks))
        first.append(
            sum((m & ~s).bit_count() for m, s in zip(masks, seen, strict=True))
        )
        seen = [s | m for s, m in zip(seen, masks, strict=True)]
        if t == cap:
            at = by_source(masks)
        if t >= cap and counts[-1] == n * n:
            break
    require(sum(first) == n * n, "reach")
    return {
        "n": row["n"],
        "k": row["k"],
        "size": n,
        "cap": cap,
        "first": first,
        "exact": counts,
        "pulse_depth": depth,
        "sign_receiver": sign_at,
        "zero_receiver": erasure_at,
        "sign_source": sign_sources,
        "zero_source": erase_sources,
        "first_half_positive_tick": first_half,
        "median_distinct": median([0, *first[1:]]),
        "at_depth_per_source": at,
        "by_depth": sum(first[: cap + 1]),
        "all_at": next((t for t, v in enumerate(counts) if v == n * n), None),
    }


def validate_pulses():
    graph = pinned(OUT / "random_sink.json", BASE)["rows"]
    saved = json.loads((OUT / "sink_time.json").read_text())["reach"]
    checks = []
    for row, rec in zip(graph, saved, strict=True):
        n = row["n"]
        if n > 16 and row["k"] != 0:
            continue
        ids = row["sinks"][0]["sites"]
        terms = [
            [(sign, 8, tuple(sorted(pair)))]
            for sign, pair in zip(row["signs"], row["parent"], strict=True)
        ]
        csr, step = compile_rows(terms)
        require(csr.csr_sha256 == row["trials"]["8"]["csr"], "frozen graph")

        def read(value, j, step=step, n=n, ids=ids, depth=rec["pulse_depth"]):
            z = np.full(n, 0.6)
            z[j] = value
            for _ in range(depth):
                z = step.step(z)
            return np.sign(z[ids])

        base = read(0.6, 0)
        source_ids = ids if n <= 64 else ids[:4]
        changes = np.array([read(-0.6, j) != base for j in source_ids])
        erased = np.array([read(0.0, j) == 0 for j in source_ids])
        for key, mask in [("sign", changes), ("zero", erased)]:
            require(
                mask.sum(1).tolist() == rec[key + "_source"][: len(source_ids)],
                "outgoing",
            )
            if source_ids == ids:
                require(mask.sum(0).tolist() == rec[key + "_receiver"], "incoming")
        checks.append(
            {
                "n": n,
                "k": row["k"],
                "sources": source_ids,
                "cancelled": int(erased.sum() - changes.sum()),
            }
        )
    (OUT / "sink_pulses.json").write_text(json.dumps(checks))
    return checks


def trial(n, k):
    rng = np.random.default_rng([662731, n, k])
    a = rng.integers(n, size=n)
    b = rng.integers(n - 1, size=n)
    b += b >= a
    sign = rng.choice([-1, 1], n)
    u = rng.uniform(-1, 1, n)
    z = rng.choice([-1, 1], n) * (rng.random(n) >= 0.25)
    native = {}
    if k < 2 and n <= 1024:
        rows = [
            [(int(s), 8, tuple(sorted((int(i), int(j)))))]
            for s, i, j in zip(sign, a, b, strict=True)
        ]
        csr, step = compile_rows(rows)
        native = {"csr": csr.csr_sha256, "err": 0.0}
        vu = u.copy()
        vz = 0.6 * z
    center = log2(log2(n))
    rec = {
        "n": n,
        "k": k,
        "loglog": center,
        "native": native,
        "min_uniform": float(abs(u).min()),
    }
    # A tiny launch coordinate forces zero at each of its consumers after one tick.
    possible = abs(u) > float(T * C / (8 * (1 - T)))
    for name in ("ternary", "uniform", "tiny_bound"):
        rec[name] = {"active": [], "dead": None}
    rec["uniform"]["all_high"] = None
    rec["uniform"]["min_threshold_gap"] = 1.0
    for t in range(STOP + 1):
        for name, x in (("ternary", z), ("uniform", u), ("tiny_bound", possible)):
            v = int(np.count_nonzero(x))
            r = rec[name]
            r["active"].append(v)
            if not v and r["dead"] is None:
                r["dead"] = t
        if t:
            require(not np.any((u != 0) & ~possible), "upper mask")
        if rec["uniform"]["all_high"] is None and (abs(u) >= 0.5).all():
            rec["uniform"]["all_high"] = t
        if native:
            require(
                np.array_equal(np.sign(vz), z)
                and np.array_equal(np.sign(vu), np.sign(u)),
                "support",
            )
            native["err"] = max(native["err"], float(abs(vu - u).max()))
        if t == STOP or (
            not z.any() and (not u.any() or rec["uniform"]["all_high"] is not None)
        ):
            break
        z = sign * z[a] * z[b]
        possible = possible[a] & possible[b]
        p = 8 * u[a] * u[b]
        h = abs(p) / (float(C) + abs(p)) - float(T)
        rec["uniform"]["min_threshold_gap"] = min(
            rec["uniform"]["min_threshold_gap"], float(abs(h).min())
        )
        u = sign * np.sign(p) * np.maximum(0, h)
        if native:
            vu = step.step(vu)
            vz = step.step(vz)
    return rec


def run():
    reach_rows = [reach(x) for x in pinned(OUT / "random_sink.json", BASE)["rows"]]
    for n in (4, 16, 64, 256, 1024, None):
        group = [r for r in reach_rows if n is None or r["n"] == n]
        total = sum(r["size"] ** 2 for r in group)
        hist = [0] + [
            sum(r["first"][i] for r in group if len(r["first"]) > i)
            for i in range(1, 97)
        ]
        print(
            n,
            total,
            sum(r["by_depth"] for r in group) / total,
            sum(sum(r["at_depth_per_source"]) for r in group) / total,
            median(hist),
            max(r["all_at"] or 97 for r in group),
        )
    panel = []
    for n, count in PLAN:
        sample = [trial(n, k) for k in range(count)]
        panel.extend(sample)
        print(
            n,
            round(log2(log2(n)), 2),
            [
                (name, [r[name]["dead"] for r in sample])
                for name in ("ternary", "uniform")
            ],
            sum(r["uniform"]["all_high"] is not None for r in sample),
            flush=True,
        )
    (OUT / "sink_time.json").write_text(
        json.dumps(
            {
                "base": BASE,
                "seed": 662731,
                "stop": STOP,
                "reach": reach_rows,
                "panel": panel,
            }
        )
    )


if __name__ == "__main__":
    run()
