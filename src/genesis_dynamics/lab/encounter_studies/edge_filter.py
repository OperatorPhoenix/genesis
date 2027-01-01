"""Conditional boundary filters on the permanently free (.6,.8) exterior."""

from fractions import Fraction as F

ANTI = (1, 0, 0, 0, 1)
PREP = "permanently free fixed exteriors, bounded norm, vanishing signed residual, four-walk anti defect squared sum O(sqrt N) per side"


POWER_PIN = "500e55ce7edd97e3a2f0ff1b5624d1341cc3e9ddc7d38526c1bf45f78cfcd4b4"
POWER_PREP = "weak B22, local registered comparison-box return, cumulative squared four-walk differences O(sqrt N)"
POWER_OBS = "outward normalized x(+20)^2 and y(-20)^2"


def power_controls():
    """Reconstruct the nominal readings. Symmetry of nearby exact returns is a premise."""
    from .fabric_freeze import ROOT, pinned

    base = ROOT / "work/geodesic_correspondence"
    doc = pinned(base / "edgepower/audit.json", POWER_PIN)
    frames = seed_frames()
    return _verify_power(doc, frames)


def seed_frames():
    from .fabric_freeze import ROOT, pinned
    from .stock_filter import require

    base = ROOT / "work/geodesic_correspondence"
    nums = iter(
        pinned(
            base / "gapmode/seed.json",
            "c0d7ab2a4fc2508f325fe666247e3406ba1052d3bc6a2bc270804357a81db010",
        )
    )
    frames = [
        {
            j: tuple(F(next(nums), 10**16) for _ in range(2 if t % 2 else 4))
            for j in range(-24, 25)
        }
        for t in range(4)
    ]
    require(next(nums, None) is None, "seed length")
    return frames


def _verify_power(doc, frames):
    from .stock_filter import require

    outer = [z for frame in frames for j, z in frame.items() if abs(j) >= 20]
    peak = max(abs(v) for z in outer for v in z[2:])
    require(all(z[1] == 0 for z in outer) and peak == F(doc["seed_max"]), "annulus")
    box = F(2, 10**9)
    require(2 * (peak + box + F(1, 10**7)) ** 2 < F(1, 10**6), "late local power")
    margin = F(16, 11 * 2**20) - F(1, 10**8) - 16 * F(3, 20) ** 2 * F(1, 10**6)
    require(margin == F(doc["clipping_margin"]) > 0, "clip beyond cut")
    for j in (-20, 20):
        k = 2 if j > 0 else 3
        early = [frame[j][k] for frame in frames[::2]]
        rotated = [(-1 if j > 0 else 1) * frame[-j][5 - k] for frame in frames[::2]]
        half = early + rotated
        rec = doc["ports"][str(j)]
        require(half + [-x for x in half] == list(map(F, rec["samples"])), "phase")
        floor = min(map(abs, half)) - box
        require(floor == F(rec["min_abs"]) > F(45, 10**7), "reference")
        require(
            2 * (floor - F(1, 10**7)) > F(doc["factor_min"]) == F(8, 10**6),
            "sign margin",
        )
    return doc


def minimum_gain_squared(coefficients):
    """Ascending powers of the walk delay. Real coefficients pair conjugate edges."""
    if not coefficients or any(type(c) not in (int, F) for c in coefficients):
        raise ValueError("expected exact real rational coefficients")
    gains = []
    for a in (F(3, 5), -F(3, 5)):
        b = F(4, 5)
        x = y = 0
        for c in reversed(coefficients):
            x, y = c + a * x - b * y, b * x + a * y
        gains.append(x * x + y * y)
    return min(gains)


def conclusion(
    coefficients,
    *,
    bounded_free_exterior,
    vanishing_port,
    filtered_square_root,
    combined_norm_limit,
):
    """Premises refer to residuals after subtracting the recovered profile."""
    if not all(
        t is True for t in (bounded_free_exterior, vanishing_port, filtered_square_root)
    ):
        return "unresolved"
    if minimum_gain_squared(coefficients) == 0:
        return "unresolved"
    return "strong" if combined_norm_limit is True else "dyadic mean square"
