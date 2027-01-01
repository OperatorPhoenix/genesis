"""Conditional Theory transfer. The occupied cone argument is analytical, not a trajectory receipt."""

import hashlib
from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .plane import require

PIN = "c105879bb505fe89391f707f898b619566acf96831bc6da58515dc9cf1ded8f0"


def certificate():
    root = ROOT / "work/geodesic_correspondence"
    r = pinned(root / "darkescape/audit.json", PIN)
    require(
        hashlib.sha256((root / "darkhistory/audit.py").read_bytes()).hexdigest()
        == r["owner"],
        "fold owner",
    )
    m = r["meta"]
    n, p, delta = m["blocks"], m["scale"], F(m["step"])
    require(
        n == 4096 and p == 2**56 and 15 * p < 2**63 and 4 * n + 24 < 16500, "driver"
    )
    require(4 * n * delta < 1 and 4 * F(1, 10**13) + F(260, p) < delta, "rounding")
    lo, hi = F(100646382419, 10**11), F(100646382435, 10**11)
    S = 2**128

    def ceil(a, b):
        return -(-a // b)

    divisor = int(lo * S)
    weights = [ceil(hi.numerator * S, hi.denominator), S]
    for _ in range(n):
        weights.append(ceil(weights[-1] * S, divisor))
    # Row 0 wraps the 8-tick boundary, the other phases carry one extra beta.
    weighted = sum(
        (12 * k + 3) * weights[k] + (4 * k + 3) * weights[k + 1] for k in range(n)
    )
    require(
        F(m["error"]) == 3 * delta * weighted / S
        and F(m["tail"]) == F(weights[n], S) * lo / (lo - 1),
        "discount bounds",
    )
    require(
        sorted(tuple(row["q"]) for row in r["rows"])
        == sorted((i, 1 - i, s) for i in (0, 1) for s in (-1, 1)),
        "A±C and B±C",
    )
    for row in r["rows"]:
        q = row["proof"]
        e, v, x, y = [F(q[k]) for k in ("dyadic", "interval", "outer", "lu")]
        require(
            min(e, v, x, y) >= 0
            and e + v + x / 10 < 1
            and e + y < 1
            and q["orientation"] == -1
            and F(q["beta"]) == lo,
            "negative orientation",
        )
    return m


LOCAL_PIN = "e6aa1775e14fe0221ec6cf857963d736bf47ca7b96e9b3557d287efb61bfa7c5"
MOVIES = ("h each tick", "normalized A power even ticks")


def local_certificate():
    data = pinned(ROOT / "work/geodesic_correspondence/localexit/audit.json", LOCAL_PIN)
    c, tau = F(16, 11), F(1, 2**20)
    a = 10 * c / (c / (1 + F(11, 100) ** 2) + 50 * (F(12, 100) - tau)) ** 2 + F(
        2000, 2500
    ) / F(119, 100)
    b = 12 * c / (c + 152 * (F(156, 1000) - tau) ** 2) ** 2
    require(
        F(data["radius_A"]) == a
        and F(data["radius_B"]) == b
        and data["rows"] == 8 * 39
        and max(a, b, F(data["h"])) < F(19, 20),
        "fixed power contraction",
    )
    gaps = dict(data["gaps"])
    require(
        set(gaps) == {"wave", "field"} and min(map(F, gaps.values())) > F(1, 1000),
        "center gaps",
    )
    return data


def local_screen(
    *,
    nominal_line,
    pure_nonzero_Q,
    weak_limit,
    occupied_forced_cone,
    movie,
    radius,
    period,
    shift,
    global_closeness=False,
    claim="rigid repetition",
):
    """Whole comparison around the amplitude-dependent onset. No fixed deadline or common witness."""
    if not all(
        flag is True
        for flag in (nominal_line, pure_nonzero_Q, weak_limit, occupied_forced_cone)
    ):
        return "unresolved"
    if (
        claim != "rigid repetition"
        or movie not in MOVIES
        or type(radius) is not int
        or radius < 19
        or period != 16
        or type(shift) is not int
    ):
        return "unresolved"
    if shift and global_closeness is not True:
        return "unresolved"
    local_certificate()
    return "exclude rigid repetition"


def screen(
    *,
    nominal_line,
    only_b22_real,
    nonzero,
    weak_limit,
    registered_small_tube,
    occupied_forced_cone,
    claim,
):
    """Weak limit means all sufficiently small nonzero magnitudes, no explicit size or deadline."""
    if claim != "indefinite confinement" or not all(
        flag is True
        for flag in (
            nominal_line,
            only_b22_real,
            nonzero,
            weak_limit,
            registered_small_tube,
            occupied_forced_cone,
        )
    ):
        return "unresolved"
    certificate()
    return "exclude indefinite confinement"
