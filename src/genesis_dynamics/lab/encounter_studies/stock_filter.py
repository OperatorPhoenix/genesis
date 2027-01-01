"""Necessary conditions on asymptotic recovery of the original occupied power only."""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import ceil

from .fabric_freeze import ROOT, pinned
from .plane import require

PINS = {
    "sourcefront": "a1a99fb06914666eb4beb0b4c008728c871a6214fa55e23f481e032bed56276a",
    "throughfront": "f3f793b6c7e877dd74cdbaae0f4bfdd1eeacda91c7009266b32eafadb2f722b6",
    "movingfront": "48d96c54d0cc209ccb29f084d2fc0e99e5bcb6070e978dfb94a4fc26ef105593",
}


def certificates():
    """Intervals cover finite fronts. The moving-source implication is analytical."""
    docs = {
        k: pinned(ROOT / "work/geodesic_correspondence" / k / "audit.json", p)
        for k, p in PINS.items()
    }
    for k, t in (("sourcefront", 12), ("throughfront", 48)):
        for arm in ("left", "right"):
            for frame in (t, t + 2):
                l, r = docs[k][arm][str(frame)]
                require(l <= r and l * r > 0, "nonzero outgoing coefficient")
    q = docs["sourcefront"]
    require(
        all(0 < l <= r and 10 * r < 11 * q["scale"] for l, r in q["guard"]["power"]),
        "class caps",
    )
    controls = docs["movingfront"]
    require(
        controls["edge_violation"] == "exact erasure"
        and controls["speed_violation"] == "only receding front",
        "source controls",
    )
    return PINS


SPEED_PIN = "543d79d87d3f5318f83bb09320cac8bda8b38aecd5929f0f42cca09f294a1b22"


@lru_cache(maxsize=1)
def caps():
    """Recompute the 48 nested field bounds, four native ticks of spatial/time margin per refinement."""
    doc = pinned(ROOT / "work/geodesic_correspondence/speedcap/audit.json", SPEED_PIN)
    c, m, R = F(16, 11), F(1199, 1000), F(144, 1000)
    require(
        10 / (c / F(15, 100) + 50 * m) < R and 16 * F(15, 100) ** 2 / 10**6 < c / 2**20,
        "weak source guard",
    )
    clock = pinned(
        ROOT / "work/geodesic_correspondence/sourcefront/audit.json",
        PINS["sourcefront"],
    )
    require(
        max(r for _, r in clock["guard"]["power"]) < clock["scale"] * F(513, 500),
        "nominal stock",
    )
    table = []
    for row in doc["rows"]:
        p, h = F(row["cap"]), F(2, 5)
        require(len(row["steps"]) == 48 and 16 * R**2 * p < c, "s monotone")
        for bound in row["steps"]:
            low = 1 / (c + 6 + F(24, 5) * h)
            require(F(1, 10) < low < R, "radii")

            # Use both endpoints even on the weak step. Subtracting tau absorbs its source.
            def up(neighbor, power, low=low):
                return max(
                    (neighbor + 16 * r * r * power) / (c + neighbor + 32 * (m * r) ** 2)
                    for r in (low, R)
                )

            weak = up(2 * h, 0)
            strong = up(2 * weak, p)
            h = min(h, F(ceil(max(weak, strong) * 10**9), 10**9))
            require(h == F(bound), "field enclosure")
        d = (3 * (1 - h * h) + 8 * h) / (5 * (1 + h * h))
        require(d == F(row["diagonal"]) and h == F(row["H"]), "coin")
        table.append((p, d))
    return tuple(table)


def speed_filter(
    *, nominal_setup, positive_occupied_limsup, outward_limit, late_cap=None, sigma=0
):
    """One outward side. late_cap must hold on the whole cone at all sufficiently late walks.
    The global speed limit is unconditional within this nominal synchronized weak-launch family.
    A limit with vanishing carried power does not count.
    """
    if (
        nominal_setup is not True
        or positive_occupied_limsup is not True
        or type(outward_limit) not in (F, int)
    ):
        return "unresolved"
    table = caps()
    if outward_limit > dict(table)[F(513, 500)]:
        return "exclude occupied product"
    if (
        type(late_cap) not in (F, int)
        or late_cap < 0
        or type(sigma) not in (F, int)
        or sigma < 0
    ):
        return "unresolved"
    if any(late_cap <= p and outward_limit > max(sigma, d) for p, d in table):
        return "exclude late cone cap"
    return "unresolved"


@dataclass(frozen=True)
class Recovery:
    # Speeds are signed limiting center velocities in sites per two native ticks.
    exact_phase0_negative23_line: bool
    synchronized: bool
    weak_nonzero_real_B22_only: bool
    uniform_localization: bool
    full_original_stock: bool
    moving_source_hypotheses: bool
    single_with_velocity_limit: bool = False
    finite_limiting_velocities: tuple | None = None

    def screen(self):
        if not all(
            v is True
            for v in (
                self.exact_phase0_negative23_line,
                self.synchronized,
                self.weak_nonzero_real_B22_only,
                self.uniform_localization,
                self.full_original_stock,
                self.moving_source_hypotheses,
            )
        ):
            return "unresolved"
        speeds = self.finite_limiting_velocities
        if speeds is None:
            if self.single_with_velocity_limit is not True:
                return "unresolved"
        elif (
            type(speeds) is not tuple
            or not speeds
            or any(type(s) not in (F, int) for s in speeds)
            or (self.single_with_velocity_limit and len(speeds) != 1)
            or (min(speeds) <= -F(3, 5) and max(speeds) >= F(3, 5))
        ):
            return "unresolved"
        certificates()
        return "exclude full recovery"
