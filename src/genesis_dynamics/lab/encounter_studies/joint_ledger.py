"""Read-only joint constraints. Each rank is cumulative within one named experiment."""

import json
from fractions import Fraction
from itertools import product

from .branch_scope import PINS as BRANCH
from .fabric_freeze import ROOT, pinned
from .lasting import COUNT, ECHO, ENTRY_COST, RESET, SCATTER
from .retention_window import BAND_PINS, EARLY, ECHO_PIN
from .stock_filter import require

CLOCK = "negative23 nominal registered 16-tick clock on the infinite line"
VELOCITY = "6ea5091cf429dbad0e62ec6ab847f7195b39624ec4d1cfe8bfd93dd422a6bcaf"


def independent(a, b):
    """All endpoint determinants enclose the 2 by 2 multilinear determinant."""
    values = [x * w - y * z for x, y, z, w in product(*a, *b)]
    require(min(values) > 0 or max(values) < 0, "unresolved joint rank")
    return min(values), max(values)


def ledger(*, clues=True, bank_dimension=None):
    """bank_dimension assumes a certified finite complement spanning all four rows."""
    if bank_dimension is not None and (
        type(bank_dimension) is not int or bank_dimension < 4
    ):
        raise ValueError(
            "jointly spanning bank requires at least four real coordinates"
        )
    pins = {
        "powerchart": BAND_PINS["powerchart"],
        "earlyphase": EARLY,
        "echoread": ECHO_PIN,
        "firstecho": ECHO,
        "rootcount": COUNT,
        "entrycost": ENTRY_COST,
        "normscatter": SCATTER["normscatter"],
        "sameclock": RESET,
        "commonimpulse": BRANCH["commonimpulse"],
        "onevelocity": VELOCITY,
    }
    if clues:
        pins["jointscale"] = BRANCH["jointscale"]
    root = ROOT / "work/geodesic_correspondence"
    docs = {
        key: pinned(root / key / "audit.json", digest) for key, digest in pins.items()
    }
    causal = "causalrank/audit.json"
    pins["causalrank"] = docs["normscatter"]["pins"][causal]
    pinned(root / causal, pins["causalrank"])
    early, remote, dc = (docs[k] for k in ("earlyphase", "echoread", "firstecho"))
    require(
        all(pair[1][0] > 0 for pair in early["predicted"]) and remote["slope"][0] > 0,
        "echo sensitivity",
    )
    powers = dc["stock"]
    total = [
        [x + y for x, y in zip(a, b, strict=True)] for a, b in zip(*powers, strict=True)
    ]
    bounds = {}
    for key, pair, scale in (
        ("stock", powers, dc["scale"] ** 2),
        ("early_fields", early["rows"], early["scale"] ** 2),
        (
            "total_right_field",
            (total, remote["rows"][1]),
            dc["scale"] * remote["scale"],
        ),
    ):
        bounds[key] = [str(Fraction(n, scale)) for n in independent(*pair)]
    walk = docs["onevelocity"]["walk"]
    for k, row in walk.items():
        n = int(k)
        q = int(row["denominator"])
        require(
            q == 5**n and q * q <= int(row["numerator"]) ** 2 <= 2 * (n + 1) * q * q,
            "grouped absolute bound",
        )
    require(
        walk["1"]["root"] == 1.4 and docs["onevelocity"]["distinct_drift_blocks"] == 4,
        "comparison only",
    )

    rows = {}

    def add(
        key,
        grain,
        bridge,
        status,
        claim,
        anchors,
        dimension=None,
        rank=None,
        candidate=CLOCK,
    ):
        require(key not in rows and all(a in pins for a in anchors), "ledger anchor")
        if type(dimension) is int and rank is not None:
            require(0 <= rank <= dimension, "ledger rank")
            free = dimension - rank
        elif rank is not None and dimension == "N":
            free = f"N−{rank}"
        elif rank is not None and dimension == "ℓ²":
            free = "infinite"
        else:
            free = None
        rows[key] = {
            "candidate": candidate,
            "grain": grain,
            "bridge": bridge,
            "status": status,
            "claim": claim,
            "anchors": anchors,
            "dimension": dimension,
            "rank": rank,
            "free": free,
        }

    chart = "two occupied stock coordinates, fixed phase and position, local derivative at nominal"
    for key, bridge, rank, anchor in (
        ("period", "16 ticks alone", 0, "powerchart"),
        (
            "single",
            "period and left B8 power after paired B6 preparation",
            1,
            "earlyphase",
        ),
        (
            "dual",
            "period and both B8 powers after paired B6 preparation",
            2,
            "earlyphase",
        ),
        (
            "mixed",
            "total stock and normalized right inner first arrival",
            2,
            "firstecho",
        ),
    ):
        add(
            key,
            chart,
            bridge,
            "witness",
            "local observational rank only",
            sorted(
                {"powerchart", anchor, "firstecho", "echoread"}
                if key == "mixed"
                else {"powerchart", anchor}
            ),
            2,
            rank,
        )
    bank = "N" if bank_dimension is None else bank_dimension
    for tag, dimension, scope in (
        ("exterior", "ℓ²", "all small occupied exterior signals, both arms and rails"),
        ("bank", bank, "finite N≥4 span including full joint complement"),
    ):
        for goal, rank in (("registered", 2), ("identical", 4)):
            add(
                tag + "_" + goal,
                scope + ", nominal medium, fixed clearance, free initial powers",
                "uninterrupted signed registration"
                + (" with identical terminal clock" if rank == 4 else ""),
                "witness",
                "local preparation codimension",
                ["normscatter", "rootcount", "entrycost", "causalrank"],
                dimension,
                rank,
            )
    add(
        "recoil",
        "sameclock exact resets in ordered limit, large clearance then increasing filter order, other terms fixed by terminal clock",
        "common weakly continuous free velocity-measure reading including atomic limits, strictly ordered under faster redistribution at fixed class powers",
        "exclusion",
        "unchanged such momentum at leading scale",
        ["sameclock", "commonimpulse"],
    )
    add(
        "mass",
        "physical interpretation",
        "clock power to calibrated inertial mass",
        "missing",
        "no established conversion",
        [],
    )
    add(
        "source",
        "preparation",
        "autonomous access to tuned exterior complement",
        "missing",
        "finite control bank does not establish a source",
        [],
    )
    add(
        "velocity",
        "periodic differentiable homogeneous linearization, nonnegative gauge, power bounded at zero momentum",
        "point impulses and rank-two quadratic static residue on one generic invertible punctured ray",
        "exclusion",
        "two independent static channels plus opposite nonzero ballistic rays with fewer than four critical components",
        ["onevelocity"],
        candidate="conditional sign-coherent comparator",
    )
    for key, bridge in (
        (
            "species",
            "independent selection of three excitation roles and inertia ratios",
        ),
        (
            "binding_law",
            "reversible binding and two transitions with shared time units",
        ),
        ("moment", "magnetic response from autonomous coupling"),
        ("long_range", "distinct neutral and charged long-distance responses"),
    ):
        add(
            key,
            "physical interpretation",
            bridge,
            "missing",
            "no demonstrated recovery after removing empirical guidance",
            [],
        )
    if clues:
        add(
            "binding",
            "componentwise reported uncertainty boxes",
            "one fitted factor times reduced mass",
            "exclusion",
            "simultaneous fit of H and Mu transition frequencies",
            ["jointscale"],
            candidate="external comparator",
        )
    return {
        "rows": rows,
        "pins": pins,
        "determinants_in_pin_coordinates": bounds,
        "scope": "Alternative rows do not add. Null means unpriced. Removing external clues does not establish physical calibration.",
    }


if __name__ == "__main__":
    print(json.dumps(ledger(), indent=2))
