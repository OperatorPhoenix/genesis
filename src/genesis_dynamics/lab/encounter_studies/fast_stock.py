"""Weak B22 asymptotic constraints. No finite release supplies limiting stocks."""

from functools import lru_cache

from .strip_bound import PINS, ROOT, F, check_cover, pinned, require, review

PIN = "7615e21b6baed15104b2ec165b2b5563a7a50f67a678c4a0bd1acdec123a71aa"


@lru_cache(maxsize=1)
def expanded():
    doc = pinned(ROOT / "work/geodesic_correspondence/faststock/audit.json", PIN)
    K = doc["K"]
    require(K == 72 and max(2 * n - 1 + n for n in range(1, 25)) < K, "cone padding")
    bounds = dict(review() + check_cover(doc["extra"], 64))
    top = bounds[F(256, 125)]
    require(top == F(doc["global_speed"]) and top < F(17, 19), "period cutoff")
    clock = pinned(
        ROOT / "work/geodesic_correspondence/sourcefront/audit.json",
        PINS["sourcefront"],
    )
    total = F(sum(b for _, b in clock["guard"]["power"]), clock["scale"])
    require(total < F(20478, 10000), "global occupied stock")
    return doc, bounds, total


@lru_cache(maxsize=1)
def audit():
    doc, bounds, total = expanded()
    K = doc["K"]
    top = bounds[F(256, 125)]
    for row in doc["cases"]:
        m = F(row["M"], 1000)
        s = F(row["speed"])
        w = row["length"] - 2 * K
        good = max(F(row["cut"]), bounds[m] + F(2 * K, w) * (bounds[m] - F(3, 5)))
        freq = (s - good) / (top - good)
        require(
            w > 0
            and 0 < freq < 1
            and freq == F(row["fraction"])
            and good == F(row["good"]),
            "frequency",
        )
    low = {q: max(m for m, d in bounds.items() if d * q < q - 2) for q in range(6, 19)}
    require(
        all(F(m) == low[q] and F(v) == F(q - 2, q) for q, v, m in doc["limits"]),
        "lower bounds",
    )
    allowed = {(a, b) for a in low for b in low if low[a] + low[b] <= total}
    require(
        allowed == set(map(tuple, doc["unresolved"])) and len(allowed) == 27, "pairs"
    )
    return frozenset(allowed), doc["cases"]


def atom_floor(speed, *, nominal_weak_line, convergence, support):
    """Mass required at a signed support point in the full occupied weak limit.
    None means no conclusion. Input speed is exact in sites per walk. No product labels.
    """
    if (
        nominal_weak_line is not True
        or convergence != "whole occupied sequence"
        or support is not True
        or type(speed) not in (F, int)
        or abs(speed) <= F(3, 5)
    ):
        return None
    return _stock_floor(speed)


def _stock_floor(speed):
    # Earliest even frame of a 341-tick reset ending at 2n-1 is 2n-342.
    # Reverse the actual walk 171 times to bound all its occupied input from frame n.
    require(341 + 171 == 512, "reset strip")
    _, bounds, _ = expanded()
    return max([F(1, 10**6)] + [m for m, d in bounds.items() if d < abs(speed)])


def quantile_screen(readings, *, nominal_weak_line, scaling_limit, observable):
    """One joint macroscopic limit, with the weakly continuous time representative.
    Entries are (s, location, dQ_s(r)/ds, atom upper bound or None), for interior
    occupied ranks 0<r<N using the first x with cumulative stock >= r. The caller
    supplies certified derivative data, not empirical peak speeds.
    """
    if (
        nominal_weak_line is not True
        or scaling_limit != "joint space-time limit"
        or observable != "interior quantile derivative"
    ):
        return "unresolved"
    floors = {}
    ceilings = {}
    velocities = {}
    for s, x, v, upper in readings:
        if (
            not all(type(a) in (int, F) for a in (s, x, v))
            or s <= 0
            or (upper is not None and (type(upper) not in (int, F) or upper < 0))
        ):
            return "unresolved"
        loc = (s, x)
        # Ordered ranks touching at an interior time have equal derivatives.
        if velocities.setdefault(loc, v) != v:
            return "exclude unequal velocities at coincident ranks"
        if upper is not None:
            ceilings[loc] = min(ceilings.get(loc, upper), upper)
        if abs(v) > F(3, 5):
            floors[loc] = max(floors.get(loc, 0), _stock_floor(v))
    totals = {}
    for (s, x), lower in floors.items():
        if lower > ceilings.get((s, x), lower):
            return "exclude local stock cap"
        totals[s] = totals.get(s, 0) + lower
    if totals and max(totals.values()) > expanded()[2]:
        return "exclude simultaneous quantile claims"
    return "unresolved"


def atom_screen(points, *, nominal_weak_line, convergence):
    """Map exact distinct support velocities to certified atom upper bounds, or None for unknown."""
    if not isinstance(points, dict) or not points:
        return "unresolved"
    total = F(0)
    for speed, upper in points.items():
        lower = atom_floor(
            speed,
            nominal_weak_line=nominal_weak_line,
            convergence=convergence,
            support=True,
        )
        if lower is None:
            continue
        if type(upper) in (int, F) and 0 <= upper < lower:
            return "exclude atom cap"
        total += lower
    if total and total > expanded()[2]:
        return "exclude support set"
    return "unresolved"


def pair_screen(
    left,
    right,
    *,
    nominal_weak_line,
    exhaustive_finite,
    limiting_stocks,
    fastest_power_returns,
    free_ahead,
):
    """q names the period in walks. Each fastest group shifts outward q-2 sites."""
    if not all(
        x is True
        for x in (
            nominal_weak_line,
            exhaustive_finite,
            limiting_stocks,
            fastest_power_returns,
            free_ahead,
        )
    ):
        return "unresolved"
    if any(type(q) is not int or q < 5 for q in (left, right)):
        return "unresolved"
    return "unresolved" if (left, right) in audit()[0] else "excluded"


if __name__ == "__main__":
    pairs, rows = audit()
    print(len(pairs), [(r["M"], float(F(r["fraction"]))) for r in rows])
