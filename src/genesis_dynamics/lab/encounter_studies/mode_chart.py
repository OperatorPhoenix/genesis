"""Finite dependencies of the nominal invariant-manifold obstruction.

In a finite invariant tangent, lift a probe eigenvector of U² by subtracting
the occupied component using invertibility on the tangent's occupied kernel.
Solve the one-variable chart jet with multiplier λ². At degree k the first
defect of the sign-restored half step must lie in ker(DR + λ^k I).
The checks below track both signs. No inverse on the entire continuum is needed.
"""

from fractions import Fraction as F

from .beat_channels import FOURTH_PIN, fast_fourth
from .fabric_freeze import ROOT, pinned
from .stock_filter import require

PIN = "17411a7fb02d3ea77f16aee20d16b335512e0827c94c7394ba18d371ef457428"
CLOSED = "f649081168d67b4d748542508629c04974d27fb31e19d6f091aa1aaf3e92fd99"
SLOW = "fad309e3c41ef0d9d4c48c53fef4eb9ad4fdf07529ebd821616d7c38b0c1d033"
PLANES = "5c45b0d102b61cff9cd602f74fe2a14dd145359005171dd1f2b3300765050e8e"
PREP = "localized finite-dimensional C4 manifold through nominal clock, invariant under 16 ticks"
OBS = "nonzero probe projection of tangent"
GRADE = "conditional invariant manifold"


def verify(fast, slow):
    root = ROOT / "work/geodesic_correspondence"
    closed = pinned(root / "closedside/audit.json", CLOSED)
    require(len(closed["leaves"]) == 2, "both parities")
    for leaves in closed["leaves"]:
        end = F(0)
        for i, d, j, k, c, margin in leaves:
            require(
                end == F(i, 3 * 2**d) and margin > 0 and 0 <= j < k < 4 and c in (0, 1),
                "closed-line minor",
            )
            end += F(1, 3 * 2**d)
        require(end == F(1, 3), "closed spectrum cover")
    fast_fourth(fast)
    rows = pinned(root / "slowline/audit.json", SLOW)["rows"]
    require(len(rows) == 2, "slow count")
    for i, (row, check) in enumerate(zip(rows, slow["rows"], strict=True)):
        require(
            row["parity"] == check["parity"] == i and F(row["defect"]) < 1,
            "slow parity",
        )
        boxes = {(s, l): (lo, hi) for s, l, lo, hi in row["outward_e6"]}
        require(
            set(boxes) == {(s, l) for s in (-1, 1) for l in (0, 2)}
            and len(check["outputs"]) == 4,
            "slow lines",
        )
        for s, l, v in check["outputs"]:
            lo, hi = boxes[s, l]
            require(0 < lo <= v * 10**6 <= hi, "slow response")
    probes = pinned(root / "boundport/audit.json", PLANES)
    rows = pinned(root / "modechart/audit.json", PIN)
    centers = [F(t["cosine_e9"], 10**9) for t in probes["trials"]]
    require(len(set(centers)) == 4 and len(centers) == 4, "four planes")
    worst = F(0)
    separation = F(1)
    for i, (x, doc) in enumerate(zip(centers, rows, strict=True)):
        order = 4 if i % 2 == 0 else 2
        require(doc["par"] == i // 2 and doc["order"] == order, "harmonic order")
        require(
            set(map(int, doc["matched"]))
            == {s * k for s in (-1, 1) for k in range(1, order + 1)},
            "both signs",
        )
        worst = max(worst, *map(F, doc["matched"].values()))
        # Broader than the refined certificates. |T'_k| ≤ k² on [-1,1].
        prev, cur = F(1), x
        for k in range(2, order + 1):
            prev, cur = cur, 2 * x * cur - prev
            gap = min(abs(cur - s * y) for y in centers for s in (-1, 1)) - F(
                k * k + 1, 10**7
            )
            separation = min(separation, gap)
    require(0 <= worst < 1 and separation > 0, "jet nonresonance")
    return {
        "occupied_max_defect": float(worst),
        "probe_gap_lower": float(separation),
        "pins": [CLOSED, PLANES, SLOW, FOURTH_PIN],
        "scope": "tangent only, localized wave jets in l2, bounded scalar jets",
    }


COST_PIN = "5621c74c0b30772835f0921eb23fa7c0f9833c256d550f903ae9f6f0ce80ed2d"
COST_PREP = "nominal fixed unit pure probe direction, exact lower jets, terminal full 16-tick mismatch"
COST_OBS = "ambient l2 wave plus scalar sup norms"


def cost_checks():
    from .beat_channels import folded

    base = ROOT / "work/geodesic_correspondence"
    data = pinned(base / "chartcost/audit.json", COST_PIN)
    planes = pinned(base / "boundport/audit.json", PLANES)
    for i, (plane, row) in enumerate(zip(planes["trials"], data["rows"], strict=True)):
        d = 2 if i % 2 else 4
        require((row["parity"], row["order"]) == (i // 2, d), "cost direction")
        c = F(plane["cosine_e9"], 10**9)
        h2 = 2 * c * c - 1
        folded_center = h2 if d == 2 else 2 * h2 * h2 - 1
        require(
            -1 < folded_center - F(d * d, 10**7)
            and folded_center + F(d * d, 10**7) < folded(F(28, 1000)),
            "away from threshold",
        )
        require(
            F(row["amplitude_lower"]) > F(22, 10**6) and F(row["edge_slack"]) > 0,
            "open coefficient",
        )
    for n, m, g in data["unit_tapers"]:
        require(F(m) == F((n + 1) * (2 * n + 1), 6 * n) and F(g) == F(1, n), "taper")
    return data["rows"]


def holder_screen(*, regularity, alpha, direction, nominal_localized_chart):
    """Ambient Hölder regularity of chart and induced dynamics at fixed registration."""
    if (
        nominal_localized_chart is not True
        or type(alpha) not in (int, F)
        or not 0 < alpha <= 1
        or direction not in ("fast", "slow")
    ):
        return "unresolved"
    if regularity == 3 and (alpha > F(1, 2) or direction == "slow"):
        return "exclude probe tangent"
    if regularity == 1 and direction == "slow" and alpha > F(2, 3):
        return "exclude probe tangent"
    return "unresolved"
