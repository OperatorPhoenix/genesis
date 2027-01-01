"""Held-out tests. No scores enter the stepper."""

from itertools import pairwise, product

import numpy as np

from . import momentum as m
from .runtime import digest, require
from .search import STORE, medium, run, score, start, sweep

CHOSEN = (2, 2, 8, 0, 1, 2)


def cut(p, i):
    q = list(p)
    q[i] = 0
    return tuple(q)


def support_velocity(h, floor):
    # Use only the final support, allowing arbitrarily unequal amplitudes.
    coords = []
    for z in h[-39:, :, :4]:
        live = (abs(z) > floor).any(1)
        start = np.flatnonzero(live & ~np.roll(live, 1))
        if live.sum() != 2 or len(start) != 1:
            return None
        coords.append(int(start[0]))
    n = h.shape[1]
    delta = (np.diff(coords) + n // 2) % n - n // 2
    if abs(delta).max() > 1:
        return None
    return {"net38": int(delta.sum()), "word": delta.tolist()}


def compare(p, gap, stim="none", phase=0, release=6, ticks=96):
    n = 65
    a = start(stim, n, 24)
    b = start("none", n, 24 + gap, mask=(7, 143)[phase])
    h = np.array([run(p, z, release) for z in (a, b, np.zeros_like(a), a + b)])
    delta = h[3] - h[0] - h[1] + h[2]
    # Reset all but a fixed 7-site receiver window and erase all auxiliary channels in both twins.
    # Reject when the other isolated core enters this window or the target has already left.
    region = slice(21, 28)
    outside = h[0, -1, :, :4].copy()
    outside[region] = 0
    require(not outside.any() and not h[1, -1, region, :4].any(), "overlap")
    later = []
    for i in (0, 3):
        z = np.zeros_like(h[0, -1])
        z[region, :4] = h[i, -1, region, :4]
        later.append(run(p, z, ticks))
    error = abs(later[0] - later[1]).max((1, 2))
    impact = abs(delta[:, region, :4]).max((1, 2))
    first = np.flatnonzero(impact > 1e-12)
    return {
        "gap": gap,
        "phase": phase,
        "stimulus": stim,
        "release": release,
        "first": int(first[0]) if len(first) else None,
        "peak": impact.max(),
        "retained": error[-1],
        "support": [[support_velocity(x, f) for f in (0, 0.001, 0.1)] for x in later],
        "outcomes": [score(x) for x in later],
        "hash": digest(h),
        "release_states": [x[0, region, :4] for x in later],
    }


def durability(p):
    results = []
    for s in ("pulse", "negative", "none"):
        for name, k in (
            ("intact", p),
            ("no source", cut(p, 0)),
            ("no spread", cut(p, 1)),
            ("no return", cut(p, 4)),
        ):
            h = run(k, start(s, 97, 50), 520)
            tail = [m.read(z[:, :4]) for z in h[-343:]]
            displacement = None
            if all(tail):
                displacement = sum(
                    int((b["x"] - a["x"] + 48) % 97 - 48) for a, b in pairwise(tail)
                )
            results.append(
                {
                    "stimulus": s,
                    "case": name,
                    "params": k,
                    "csr": medium(k, 97)[0].csr_sha256,
                    "outcome": score(h),
                    "net342": displacement,
                    "tail": tail[-20:],
                    "outer_extent": int((h[-1, :, 4] > 0).sum()),
                }
            )
    return results


def stress(p):
    rows = []
    for i, kind in product(
        range(16), ("random", "sign", "kick", "continual", "damage")
    ):
        seed = 92014 + i
        rng = np.random.default_rng(seed)
        z = start("none", 39, 17, mask=161)
        if kind == "random":
            z[17:19, :4] = rng.uniform(-1, 1, (2, 4))
        if kind == "sign":
            z[17:19, :4] = m.AMP * rng.choice([-1, 1], (2, 4))
        if kind == "kick":
            z += rng.uniform(-1e-8, 1e-8, z.shape)
        if kind == "damage":
            z[17 + i // 8, i % 4] = 0
        noise = 1e-12 if kind == "continual" else 0.0
        h = run(p, z, 96, noise, seed)
        rows.append(
            {
                "kind": kind,
                "seed": seed,
                "noise": noise,
                "start": digest(z),
                "outcome": score(h),
            }
        )
    return rows


def winding_trials():
    from .architecture import clock_seed
    from .clock_trials import locate
    from .encounters import trace
    from .exterior import medium as field
    from .runtime import winding
    from .stress import detect
    from .worlds import audit

    all_rows = []
    for name, kw in (
        ("intact", {}),
        ("no source", {"source": 0}),
        ("no spread", {"spread": 0}),
        ("no feedback", {"feedback": 0}),
    ):
        csr, st = audit(field(16, **kw))
        for q, k in product((-1, 1), range(4)):
            z = clock_seed(1, q, True, 16)
            for _ in range(k):
                z = z[..., [1, 0, 3, 2]] * [-1, 1, -1, 1]
            z = np.pad(z, ((0, 0), (0, 0), (0, 1)))
            h = trace(st, z, 64)
            contours = []
            for state in h[-17:]:
                obs = locate(state)
                contours.append(winding(obs[1]) if obs else None)
            hit = detect(h[-17:, :, :, :4])
            ext = np.where(h[-1, :, :, :4].any(-1), 0, h[-1, :, :, 4])
            all_rows.append(
                {
                    "case": name,
                    "q": q,
                    "phase": k,
                    "csr": csr.csr_sha256,
                    "hash": digest(h),
                    "exterior": ext.max(),
                    "observed": hit,
                    "winding": contours,
                }
            )
    return all_rows


def verify():
    from .diversity import explore

    open_search = explore()
    rows, best, div = sweep(STORE / "search")
    p = tuple(best["params"])
    require(p == CHOSEN, "winner changed, review selection")
    released = [
        compare(p, d, s, k, r)
        for d, s, k, r in product(
            range(6, 13), ("pulse", "negative", "none"), range(2), (5, 6)
        )
    ]
    ablations = [compare(cut(p, i), 8) for i in (0, 1, 4)]
    return {
        "rows": rows,
        "best": best,
        "open": open_search,
        "diversity": div,
        "durability": durability(p),
        "release": released,
        "cuts": ablations,
        "stress": stress(p),
        "winding": winding_trials(),
    }
