"""Conditional use of Theory's pinpower certificate. No numerical orbit is promoted to exact."""

from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .plane import require


def certificate():
    receipt = pinned(
        ROOT / "work/geodesic_correspondence/pinpower/audit.json",
        "0ce9398b0214104ef6bb28207dae410c637bab23b7b7534fbf08f5bfde209cf5",
    )
    require(
        F(receipt["radius"]) == F(2, 10**9)
        and receipt["size"] == 2352
        and F(receipt["ext"]) < F(1, 10),
        "scope",
    )
    for key in ("dark", "result"):
        q = receipt[key]
        d = F(q["rounding"]) + F(q["variation"]) + F(q["exterior"]) / 10
        require(
            0 <= d == F(q["factor"]) < 1
            and F(q["columns"]) / (1 - d) == F(q["sensitivity"]) < 74000,
            "comparison",
        )
    return receipt


WIDE_PIN = "7b0e39cb240149ba261e029884767967f3d2a5c0e248fad65e0252091e61f10d"


def wide_certificate():
    """Check Theory's interval receipt. The determinant enclosure belongs to Theory."""
    import hashlib

    base = ROOT / "work/geodesic_correspondence"
    wide = pinned(
        base / "powerchart/wide.json",
        WIDE_PIN,
    )["wide"]
    require(
        wide["owner"]
        == hashlib.sha256((base / "sourcegrowth/audit.py").read_bytes()).hexdigest(),
        "growth owner",
    )
    rows = wide["rows"]
    require(
        F(wide["radius"]) == F(2, 10**9)
        and [F(r["beta"]) for r in rows] == [F(503, 500), F(1007, 1000)]
        and [r["orientation"] for r in rows] == [-1, 1],
        "growth bracket",
    )
    for row in rows:
        e, v, x, y = (F(row[k]) for k in ("dyadic", "interval", "outer", "lu"))
        require(
            min(e, v, x, y) >= 0 and e + v + x / 10 < 1 and e + y < 1, "growth error"
        )
    return wide


def screen(
    *,
    rule,
    paired,
    infinite_line,
    square_summable,
    exact_return_ticks,
    interior,
    far_h,
    far_r,
    far_wave,
    claim=None,
    odd_lower=0,
    difference_lower=0,
    power_upper=None,
):
    """Bounds over all frames. Both compared states must satisfy the same box.
    interior bounds sup error from the certified seed at |j|<=24.
    power_upper bounds max absolute even-A parity total difference.
    Inputs are certified bounds supplied by caller, never trajectory estimates.
    """
    if rule != "new128 negative" or not (
        paired and infinite_line and square_summable and exact_return_ticks == 16
    ):
        return "unresolved"
    radius = F(2, 10**9)
    for bound, limit in (
        (interior, radius),
        (far_h, radius),
        (far_r, radius),
        (far_wave, F(1, 50000)),
    ):
        if type(bound) not in (int, F) or not 0 <= bound <= limit:
            return "unresolved"
    for v in (odd_lower, difference_lower, power_upper):
        if v is not None and (type(v) not in (int, F) or v < 0):
            return "unresolved"
    certificate()
    # Reflection plus quarter cycle preserves the comparison box and parity totals.
    # Uniqueness forces that symmetry and hence the relative eight-tick return.
    if claim == "broken quarter symmetry":
        return "exclude symmetry breaking"
    if claim == "linear stability":
        wide_certificate()
        return "exclude linear stability"
    if odd_lower is not None and odd_lower > 0:
        return "exclude odd capture"
    if (
        power_upper is not None
        and difference_lower is not None
        and difference_lower > 74000 * power_upper
    ):
        return "exclude write"
    return "unresolved"
