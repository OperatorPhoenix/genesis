"""Alternating-pairs negative release. Five-walk relative recurrence and moving cuts."""

import json

import numpy as np

from .dark_force import raw
from .gap_release import require, start, write
from .pair_removal import flat, main
from .plane import OUT

PIN = "c5127d78fb715acd4de47cba95e427b4d20ab6907761d9d8a7271fd1ef35dc14"


def controls():
    from fractions import Fraction

    from .fabric_freeze import ROOT, pinned

    rows = pinned(ROOT / "work/geodesic_correspondence/fastline/audit.json", PIN)[
        "samples"
    ]
    require(
        [r["q"] for r in rows] == [5, 6, 7, 12, 25]
        and all(
            r["nonfree_misses"] > 0 and r["free"] > 0 and Fraction(r["max_spent"]) < 1
            for r in rows
        ),
        "stencil controls",
    )
    require(
        np.array_equal(np.convolve([-1, 3, -3, 1], [3, 4, 3]), [-3, 5, 0, 0, -5, 3]),
        "unit roots",
    )
    return rows


def recurrence(
    *,
    q,
    shift,
    kind,
    history,
    bounded_line,
    positive_coins,
    free_ahead,
    retained,
    uniform_limit_guards=False,
):
    """History means whole space-time movie for one class or all occupied power.
    Expanding comparisons require error tending to zero on growing space AND time
    windows, a fixed-width positive stock subsequence and admissible limiting coins.
    For whole occupied negative-clock returns, free ahead can follow from bath reset.
    """
    if (
        type(q) is not int
        or type(shift) is not int
        or q < 5
        or abs(shift) != q - 2
        or kind not in ("power", "plus", "minus")
        or not all(
            x is True for x in (bounded_line, positive_coins, free_ahead, retained)
        )
    ):
        return "unresolved"
    if history != "exact movie" and not (
        history == "vanishing error on expanding windows"
        and uniform_limit_guards is True
    ):
        return "unresolved"
    if q == 5 or kind == "plus":
        return "excluded"
    return "unresolved"


def candidate(snapshot, *, wave_tol, min_stock):
    """Finite comparison only. Require a declared absolute stock floor at both ends."""
    from math import isfinite

    if not snapshot or not snapshot.get("shift") or snapshot.get("mass") is None:
        return "unresolved"
    if min_stock is None or not isfinite(min_stock) or min_stock <= 0:
        return "unresolved"
    s = snapshot["shift"]
    vals = [snapshot["mass"], s.get("diff"), s.get("plus"), s.get("minus"), wave_tol]
    if any(x is None or not isfinite(x) for x in vals) or wave_tol < 0:
        return "unresolved"
    if min(s["plus"], s["minus"]) > wave_tol:
        return "wave mismatch"
    if min(snapshot["mass"], snapshot["mass"] + s["diff"]) < min_stock:
        return "insufficient stock"
    return "finite candidate"


def compare(a, b):
    p, q = (a * a).sum(0), (b * b).sum(0)
    return {
        "plus": np.linalg.norm(b - a) / np.linalg.norm(a),
        "minus": np.linalg.norm(b + a) / np.linalg.norm(a),
        "power": abs(q - p).sum() / p.sum(),
        "diff": q.sum() - p.sum(),
    }


def run(march, fn):
    n = 9216
    j = np.arange(n) - n // 2
    v = start(n)
    flip = np.isin(j % 4, [1, 2])
    v[flip, 4:8] = v[flip][:, [5, 4, 7, 6]]
    q = flat(raw(v))
    old = json.loads((OUT / "gap_tracks.json").read_text())["rows"]
    prev = None
    rows = []
    history = {}
    phases = []
    err = 0.0
    for m in range(4096):
        if m:
            march(q, 2)
        require(not q[2:, [0, -1]].any(), "edge")
        a = q[3:5]
        power = (a * a).sum(0)
        budgets = np.array([power[(j - m) % 2 == k].sum() for k in (0, 1)])
        if m == 0:
            nominal = budgets
        err = max(err, abs(budgets - nominal).max())
        if m < 100:
            continue
        # Track strongest 17-site window on left, independent of expected speed.
        win = np.convolve(power[: n // 2 - 1], np.ones(17), "valid")
        best = int(win.argmax() + 8)
        if m <= 216:
            ref = old[m][1]
            require(
                best - n // 2 == ref[0]
                and abs(win.max() / power.sum() - ref[1]) < 1e-10,
                "native match",
            )
        if m >= 105:
            old_best, frame = history[m % 5]
            k = old_best - 3
            phases.append(
                dict(
                    m=m - 5,
                    best=old_best - n // 2,
                    **compare(frame, a[:, k - 8 : k + 9]),
                )
            )
        history[m % 5] = (best, a[:, best - 8 : best + 9].copy())
        if m % 5:
            continue
        center = n // 2 - 2 - 3 * m // 5
        row = {
            "m": m,
            "best": best - n // 2,
            "fixed": center - n // 2,
            "left": power[j < 0].sum(),
            "peak": power[best - 8 : best + 9].max(),
        }
        for key, i, r in (("core", best, 8), ("wide", best, 32), ("ray", center, 8)):
            l, h = i - r, i + r + 1
            mass = power[l:h]
            row[key] = {
                "mass": mass.sum(),
                "ahead": power[:l].sum(),
                "behind": power[h : n // 2].sum(),
                "classes": [mass[(j[l:h] - m) % 2 == k].sum() for k in (0, 1)],
                "center": mass @ j[l:h] / mass.sum(),
            }
            if rows:
                k = n // 2 + rows[-1]["best" if key != "ray" else "fixed"] - 3
                rows[-1][key]["shift"] = compare(
                    prev[:, k + 3 - r : k + 4 + r], a[:, k - r : k + 1 + r]
                )
                if key == "core":
                    rows[-1][key]["recenter"] = compare(
                        prev[:, k + 3 - r : k + 4 + r], a[:, l:h]
                    )
        rows.append(row)
        prev = a.copy()
    require(err < 1e-10, "power")
    write(
        "front_return",
        {"phases": phases, "rows": rows, "budgets": nominal.tolist(), "error": err},
    )


if __name__ == "__main__":
    main(run)
