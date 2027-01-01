"""Conditional positive-class bounds and finite relocation checks."""

from fractions import Fraction

from .fabric_freeze import ROOT, pinned
from .graft_review import read, require, write

PIN = "5b9324bec7a2fa2ab42f0029f1d87609b8409b29038d0adf5d08e3e893eb4a09"


def excludes(lower, radius, error, *, calibrated, weights):
    if not calibrated or len(weights) != 2 or min(weights) < 0 or max(weights) <= 0:
        return None
    require(min(radius, error) >= 0, "nonnegative budgets")
    return 2 * (Fraction(str(radius)) + Fraction(str(error))) < lower


def run():
    data = pinned(ROOT / "work/geodesic_correspondence/positivegrain/audit.json", PIN)
    scale = data["scale"]
    bounds = []
    for i in range(2):
        a, b, c = [data["centers"][str(t)][i] for t in (8, 368, 640)]
        bounds.append(Fraction(79 * b[0] - 34 * a[1] - 45 * c[1], 79 * scale))
    # Occupied parity powers are constant, hence weighting once gives a
    # convex combination of chords. No time-dependent reweighting.
    lower = min(bounds)
    require(lower > Fraction(3533, 100), "positive classes")
    moved = []
    for row in read("body_affine"):
        hist = row["trace"]
        late = [q for t, q in hist.items() if int(t) >= 320]
        # At least half of all power in a 17-site window entirely beyond the cut.
        if all(
            abs(q["best_center"]) > 24 and 2 * q["best17"] > q["total"] for q in late
        ):
            moved.append(
                {
                    "name": row["name"],
                    "minimum": min(q["best17"] for q in late),
                    "samples": len(late),
                    "locations": [
                        min(q["best_center"] for q in late),
                        max(q["best_center"] for q in late),
                    ],
                }
            )
    write(
        "grain_filter",
        {
            "pin": PIN,
            "bounds": list(map(str, bounds)),
            "lower": str(lower),
            "relocated": moved,
            "scope": "fixed nonnegative nonzero weights of occupied classes, calibrated on truncations, 2(R+epsilon) upper bound",
        },
    )


if __name__ == "__main__":
    run()
