"""Selected whole-time scattering histories, distinct from launch experiments."""

from fractions import Fraction as F

import numpy as np

from .fabric_freeze import ROOT, pinned
from .stock_filter import require

WAVE = "3a384283803eec4aaf393ae1968fdda44aa16306233db50d506f52c4bdb9e96d"
BALANCE = "bdfa4e740119c33e52998bc7ba79276ed47ee0627429e6e72094d6ba6bbfc63c"
CHECK = "4373e8146250083dba73377c4c08aafca8de921e8854fedf508a85f5904258e8"
RULE = "nominal synchronized negative23 line"
PREP = "infinite active line, occupied timing only, nominal past clock, selected small two-sided l1 solutions for smooth compact open-band incident spectra"
TIME = "whole-time separated asymptotes"
GRADE = "conditional nonlinear scattering"
CHARGE = "bounded quadratic free forms invariant under four walks, separate wings, continuous calibration at incoming clock, arbitrary intrinsic registered clock term, o(t^2) balance for all packets"
ODD = "nonzero wing-odd part on a positive measure set"
WRITE = "open image in two final clock powers at fixed incident class powers"
MOVIE = "incoming free power movie determines settled clock"
LIMIT = "small amplitudes at fixed narrow bands"


def ranks(box, observed):
    """Rational left inverse residual on ten real entries plus skew separation."""
    K = 2 * box["scale"]
    S = np.array([[F(l + h, K) for l, h in row] for row in box["out"]], object)
    q = max(F(h - l, K) for row in box["out"] for l, h in row)
    require(S.shape == (4, 4) and abs(S).max() + q < 1, "entry bound")
    for row, vals in zip(box["out"], observed, strict=True):
        for (l, h), x in zip(row, vals, strict=True):
            require(l <= F(x) * box["scale"] <= h, "independent carrier")
    basis = [
        np.kron(Q, np.diag([1, -1])).astype(object)
        for Q in (
            [[1, 0], [0, 0]],
            [[0, 1], [1, 0]],
            [[0, 0], [0, 1]],
            [[0, 1], [-1, 0]],
        )
    ]
    skew = basis.pop()
    Z = np.stack(
        [x[np.triu_indices(4)] for x in [S.T @ m @ S for m in basis] + basis], 1
    )
    # Floating proposal only. A varying column has at most four products.
    J = np.array(
        [
            [F(round(float(x) * 2**32), 2**32) for x in row]
            for row in np.linalg.pinv(Z.astype(float))
        ],
        object,
    )
    price = max(abs(J @ Z - np.eye(6, dtype=int)).sum(1) + 24 * q * abs(J).sum(1))
    lower = (S.T @ skew @ S)[0, 3] - 8 * q
    require(
        price < 1 and lower > 0 and skew[0, 3] == 0,
        "six real plus two imaginary columns",
    )
    # Two independently phased pairs of disjoint folded bands.
    cols = [
        [-2 * sum(S[j, 1] * S[j, k] for j in (i, i + 1)) for i in (0, 2)]
        for k in (3, 2)
    ]
    (a, b), (c, d) = cols
    area = abs(a * d - b * c) - 32 * q * (max(map(abs, (a, b, c, d))) + 8 * q)
    require(area > F(46, 100000), "two independent changes")
    return {"real_price": str(price), "skew_floor": str(lower), "area_floor": str(area)}


FORCED = "ffb09047d3959da6f9e0f17a573817d2a72c9062e126f0dd0a11ecb39af2a789"
READINGS = (
    "continuous on full real velocity-wing norm spaces, zero at zero, separate additive wings, "
    "four-walk invariant, common positive scale s(t), o(s(t)) balance with intrinsic clock term, "
    "leading limits on actual t u + o(t) packets including reflected histories and changed clock"
)
DIRECTION = "nonzero leading difference under physical reflection with two-walk advance"


def dense_ranges(box, proof):
    """Check interval determinants at the carrier. Analyticity extends rank a.e."""
    from itertools import permutations, product

    require(proof["pin"] == WAVE and proof["order"] == "all LL LR RL RR", "wing order")
    wings = ((0, 2), (1, 3))
    blocks = [(range(4), range(4)), *product(wings, repeat=2)]
    for (rows, cols), expected in zip(blocks, proof["det"], strict=True):
        lo = hi = 0
        for perm in permutations(cols):
            inversions = sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])
            left = right = (-1) ** inversions
            for i, j in zip(rows, perm, strict=True):
                endpoints = [x * y for x in (left, right) for y in box["out"][i][j]]
                left, right = min(endpoints), max(endpoints)
            lo += left
            hi += right
        den = box["scale"] ** len(rows)
        require(
            lo * hi > 0 and [F(lo, den), F(hi, den)] == list(map(F, expected)),
            "carrier determinant",
        )


JOINT = "8597948630eabbb038201d2a2001ba63d0a734e3dad4d90a8797146acdf26797"
COMMON = (
    "same joint free calibration before and after on both wings, intrinsic registered clock term "
    "without regularity, actual separated balances on every smooth ray including reflections, "
)
CONT = (
    COMMON
    + "continuous common leading reading on actual packets at common positive scale with raywise little-o errors"
)
QUAD = (
    COMMON + "bounded real quadratic invariant under four walks, raywise o(t^2) errors"
)
BAND_ODD = "reflection-sensitive on every open band around zero detuning"
EXTRA_WEIGHT = "independent quadratic free charge beyond the two class powers"
WEIGHTS = "arbitrary real weighted class powers admissible"


def joint_check(box, proof):
    # Empty propagation J,-J in even/odd slots. Pull back the incoming frame.
    scale = box["scale"]
    require(proof["pin"] == WAVE and proof["scale"] == scale, "joint frame")

    def mul(a, b):
        products = [x * y for x in a for y in b]
        return min(products) // scale, -(-max(products) // scale)

    def mm(a, b):
        def dot(row, col):
            return tuple(
                map(sum, zip(*(mul(x, y) for x, y in zip(row, col, strict=True))))
            )

        return [[dot(row, col) for col in zip(*b)] for row in a]

    def neg(a):
        return -a[1], -a[0]

    t = [[neg(b), a, d, neg(c)] for a, b, c, d in box["out"]]
    for _ in range(5):
        t = mm(t, t)
    gram = mm(list(zip(*t)), t)
    floors = [
        row[i][0] - sum(max(map(abs, x)) for j, x in enumerate(row) if i != j)
        for i, row in enumerate(gram)
    ]
    require(
        floors == proof["lower"] and min(floors) * 100000 > 104053 * scale,
        "32nd power Gram",
    )
    cols = []
    for j in (1, 3):
        col = []
        for i in (0, 2):
            x, y = [mul(box["out"][k][j], box["out"][k][j]) for k in (i, i + 1)]
            col.append([scale * int(i + 1 == j) - x[h] - y[h] for h in (1, 0)])
        cols.append(col)
    (a, b), (c, d) = cols
    det = [x + y for x, y in zip(mul(a, d), neg(mul(b, c)))]
    require(
        cols == proof["columns"] and det == proof["det"] and 400 * det[1] < -scale,
        "independent deficit directions",
    )


SEAM = "0a83ab7a64f88df48276a94380e251f7cbcf5baa7af0ae012cc9e24fa9a43cc2"
SEAM_CHECK = "1d0acc2ee2f2e314e3d5e34f85df98de4a308cfdb70d55fafd9c8bda0455c3a5"


NATIVE = (
    "time-independent conserved native F on all selected histories, C1,1 near registered clock "
    "on paired signal l2 and scalar sup chart, vanishing mixed signal difference across remote opposite wings uniformly on a small ball"
)
EXCESS = "nonvanishing order-two excess after subtracting clock value and intrinsic stock gradient times incident class powers"
WEAK = "whole-time asymptotes first, then amplitude to zero on each fixed smooth ray"


def seam_ranks(box, observed):
    """Check independent jet solves and bound realified inverse residuals exactly."""
    scale = box["scale"]
    matrices = []
    errors = []
    for name in ("base", "alias"):
        transfer = box[name]
        require(
            0 <= F(transfer["defect"]) < 1
            and len(transfer["radius"]) == 4
            and all(0 <= w * 100000 < scale for w in transfer["radius"]),
            "transfer defect",
        )
        intervals = np.array(transfer["transfer"], object)
        x = np.array(observed[name], object)
        require(
            intervals.shape == (4, 4, 2, 2) and x.shape == (4, 4, 2),
            "two complex transfers",
        )
        x = np.vectorize(F, otypes=[object])(x)
        lo, hi = intervals[..., 0], intervals[..., 1]
        require(
            (lo <= scale * x).all() and (scale * x <= hi).all(),
            "independent detuned solve",
        )
        require(max(abs(intervals).flat) < 2 * scale, "entry bound")
        errors.append(max((hi - lo).flat) * F(1, 2 * scale))
        matrices.append((lo + hi) * F(1, 2 * scale))
    rows = [(i, j) for i in range(4) for j in range(4) if i % 2 != j % 2]
    cols = [(i, j) for i in range(4) for j in range(4) if i % 2 == j % 2]
    result = {}
    for name, Y in zip(("same", "mixed"), matrices, strict=True):
        require(0 <= box[name] < scale, "directed price")

        def entry(i, j, k, l, Y=Y):
            a, b = matrices[0][i, k]
            c, d = Y[j, l]
            return a * c + b * d, a * d - b * c

        parts = np.array(
            [[entry(i, j, k, l) for i, j in cols] for k, l in rows], object
        )
        re, im = parts[..., 0], parts[..., 1]
        M = np.block([[re, -im], [im, re]])
        J = np.vectorize(lambda x: F(round(x * 2**40), 2**40), otypes=[object])(
            np.linalg.inv(M.astype(float))
        )
        # Each real entry sums two products, with four factors bounded by two.
        price = max(
            abs(J @ M - np.eye(16, dtype=int)).sum(1)
            + 16 * 8 * max(errors) * abs(J).sum(1)
        )
        require(price < 1, "realified separation rank")
        result[name] = str(price)
    return result


STOCK = "e8b8fe559194d2516d393b3c9d617dd0f380d6d55d802d5198b7da2fd71d1274"
PATCH = PREP.replace(
    "nominal past clock", "every base in a connected small open clock patch"
)
COMMON = "time-independent conserved native reading on full paired chart, signal l2 and scalar sup, "
BIN = (
    COMMON
    + "Frechet C2, mixed changes vanish for remote ordered groups even on same side"
)
OPPOSITE = ", mixed changes vanish for remote opposite groups on a small signal ball"
ANALYTIC = COMMON + "real analytic" + OPPOSITE
FINITE = COMMON + "C^k for specified finite k >= 4" + OPPOSITE
AFFINE = "deviation from a common affine function of both class powers at sufficiently small finite strengths"
JET = "residual beyond common affine class calibration fails to be little-o of amplitude^k"
BIN_GRADE = "conditional exact by velocity partition"
SERIES_GRADE = "conditional exact by analytic summation"
JET_GRADE = "conditional through specified order"


def fourth_check(box, proof):
    """Independent inverse perturbation bound for all four polarized factors."""
    require(proof["pin"] == WAVE and len(proof["coeff"]) == 4, "carrier dependency")
    scale = 2 * box["scale"]
    S = np.array([[F(a + b, scale) for a, b in row] for row in box["out"]], object)
    e = max(F(b - a, scale) for row in box["out"] for a, b in row)
    J = np.vectorize(lambda x: F(round(x * 2**40), 2**40), otypes=[object])(
        np.linalg.inv(S.astype(float))
    )
    norm = max(abs(J).sum(1))
    cost = max(abs(J @ S - np.eye(4, dtype=int)).sum(1)) + 4 * norm * e
    require(cost < 1, "carrier inverse")
    error = cost * norm / (1 - cost)
    width = error * (2 * norm + error) + e * (2 * abs(S).max() + e)
    floor = F(9, 1000)
    for (i, j), interval in zip(
        ((i, j) for i in (0, 2) for j in (1, 3)), proof["coeff"], strict=True
    ):
        val = J[i, i + 1] * J[j, j - 1] - S[i + 1, i] * S[j - 1, j]
        lo, hi = map(F, interval)
        require(
            lo <= hi
            and (lo > floor or hi < -floor)
            and abs(val) > floor + width
            and lo - width <= val <= hi + width,
            "polarized fourth factor",
        )
    return str(width)


READSPAN = "13fb90ccd7a47325d721d5bc7491229c4876399768654a8e1c651880f78794a8"
CONTROL = "independent sign quartet on nominal clock, common prior state, appropriate asymptotic end or reflection, truncated opposite unit packets at |j| >= ceil(v m), 0<v<.6"
READER = "C2 conserved native F on selected occupied family, continuous odd carrier weights with max diagonal norm a>0, common reader counting every dependency including nonlinear aggregation, native speed one"
SPAN = "absolute error <= 2 a t^2 / 23900 on all four controls with aperture A + 2T < 2 ceil(v m)"
WAIT = "fixed band chosen for v, sufficiently small fixed amplitude t then sufficiently remote walk m divisible by eight"
APERTURE = "conditional necessary aperture"


def rectangle_floor(values, *, distance, aperture, ticks):
    """Sharp uniform error floor from disjoint dependency cones alone.

    Inputs in ++,+-,-+,-- order, with identical prior records. Count the
    entire dependency aperture per additive term. None leaves overlap open.
    """
    require(
        all(type(x) is int and x >= 0 for x in (distance, aperture, ticks)),
        "integer geometry",
    )
    if aperture + 2 * ticks >= distance:
        return None
    pp, pm, mp, mm = map(F, values)
    return abs(pp + mm - pm - mp) / 4


def readspan_check(proof):
    import hashlib
    import json

    from .gap_mode import signed_rows

    n = 11
    pattern = []
    for i, row in enumerate(signed_rows(n, None)):
        terms = []
        for sign, weight, src in row:
            offsets = [((j // 23 - i // 23 + n // 2) % n - n // 2, j % 23) for j in src]
            require(all(abs(dx) <= 1 for dx, _ in offsets), "native dependence")
            terms.append((sign, weight, offsets))
        pattern.append(terms)
    require(
        len(pattern) == 23 * n
        and pattern == pattern[:23] * n
        and sum(map(len, pattern[:23])) == proof["terms"] == 680
        and hashlib.sha256(json.dumps(pattern[:23]).encode()).hexdigest()
        == proof["shape"],
        "native template incl shunts",
    )
    require(
        hashlib.sha256(
            (ROOT / "work/geodesic_lab/natural/mix_exact.py").read_bytes()
        ).hexdigest()
        == proof["mix"],
        "carrier floor owner",
    )
    require(
        F(1, 23900) < F(proof["cost"]) <= F(proof["witness"]) < F(4206, 10**8)
        and F(proof["mixed"]) == 4 * F(proof["error"]) == F(8, 23900),
        "strict mixed floor",
    )


CAUSAL = "dd786931d03ec18b5506572d4ed7437eab383dddb86af6553adfec356a207bf7"
CAUSAL_CHECK = "7917880c0d9d9e247dc874ce5a90a891bf1764e9c3f3e22ffe9e8dbb7a90ccfc"
REMOTE = (
    "nominal infinite-line phase-zero clock, occupied A finite perturbation only, "
    "arbitrary fixed clearance then fixed correction bank, both rails and arms, "
    "small real amplitudes selected for causal compatibility and zero overlap, "
    "both classes populated, no later edits"
)
TERMINAL = "open image of settled clock powers at identical total class powers"
LAUNCH = "conditional finite-support preparation existence"
SETTLE = "settlement plus strong free scattering at infinite time"
PROFILES = "continuous state reading conserved between all phase-zero sections for every corrected small smooth incident family at all sufficiently large delays"
BRIDGE = "phase-zero conservation on the limiting occupied scattering family"


PHASES = "two free phases with exact power matching via initial scales"


def causal_check(box, independent):
    """Check the directed sweep margins and separate slot/port replay."""
    require(box == independent["certificate"], "joint arrival receipt")
    layers = box["extra"]
    require(
        layers == 15
        and box["section"] == 245 + 4 * layers
        and box["rows"] == 1176 + 16 * layers
        and box["ports"] == 8
        and F(box["radius"]) == F(1, 10**13),
        "phase 6 wave and radii, phase 7 field and radii",
    )
    require(
        0 < F(box["upper"]) < 1 and 0 <= F(box["gram"]) < 1 - F(box["upper"]) ** 2,
        "strict contraction versus input Gram lower bound",
    )
    require(
        0 < F(independent["exterior"]) < F(8, 100)
        and 0 < box["r_bound"] * F(1, 10) ** (layers + 1) < F(1, 10**15),
        "absorb omitted radius layer",
    )
    require(
        len(independent["port_error"]) == 8
        and all(
            0 <= e < 1e-13
            for e in [independent["state_error"], *independent["port_error"]]
        ),
        "independent phase and arrival conventions",
    )
    # w^4=-1 gives two conjugate pairs, each with a common real lambda.
    # |Im B|^2 = lambda^2 / (2 b^2), lambda^2=(16-5 sqrt(7))/9.
    require(
        F(16, 9) - F(5, 9) * F(8, 3) > 0 and F(8, 3) ** 2 > 7,
        "outward rail separates neutral conjugates",
    )


def register(add, hashes):
    root = ROOT / "work/geodesic_correspondence"
    box = pinned(root / "writewave/audit.json", WAVE)
    proof = pinned(root / "writebalance/audit.json", BALANCE)
    observed = pinned(ROOT / "work/geodesic_lab/natural/writewave_check.json", CHECK)
    require(
        proof["pin"] == WAVE
        and F(box["defect"]) < 1
        and F(proof["price"]) < 1
        and F(proof["skew"]) > 0,
        "matched transfer",
    )
    detail = ranks(box, observed["matrix"])
    cases = proof["cases"]
    require(
        proof["scale"] == 10**9
        and cases[0][1][1] < 0
        and cases[2][0][1] < 0 < cases[3][0][0],
        "opposite writes",
    )
    detail.update(
        wave=WAVE,
        independent=CHECK,
        chart=hashes["powerchart"],
        neutral=hashes["neutralband"],
        cases_e9=cases,
        scope="Existence via two-sided inversion. No finite-launch attraction or generic preparation claim.",
    )
    hashes.update(writewave=WAVE, writebalance=BALANCE, writeforced=FORCED)
    forced = pinned(root / "writeforced/audit.json", FORCED)
    dense_ranges(box, forced)
    seam = pinned(root / "seamcharge/audit.json", SEAM)
    independent = pinned(ROOT / "work/geodesic_lab/natural/seam_check.json", SEAM_CHECK)
    prices = seam_ranks(seam, independent)
    hashes["seamcharge"] = SEAM
    add(
        "seamcharge",
        RULE,
        PREP,
        NATIVE,
        WEAK,
        EXCESS,
        False,
        {
            "real_inverse_prices": prices,
            "independent": SEAM_CHECK,
            "density": FORCED,
            "wave": WAVE,
            "scope": "Phase zero every eight walks. Opposite-wing additivity of subsequential limits and dense mixing force bounded quadratic forms. Equal and pi/4-alias ranks eliminate excess almost everywhere. No finite-amplitude or unused timing conclusion.",
        },
        grade=GRADE,
    )
    fourth = pinned(root / "stockonly/audit.json", STOCK)
    width = fourth_check(box, fourth)
    hashes["stockonly"] = STOCK
    for obs, key, time, grade, source in (
        (BIN, AFFINE, TIME, BIN_GRADE, "stockonly_bins"),
        (ANALYTIC, AFFINE, TIME, SERIES_GRADE, "stockonly_series"),
        (FINITE, JET, WEAK, JET_GRADE, "stockonly_jets"),
    ):
        add(
            "stockonly",
            RULE,
            PATCH,
            obs,
            time,
            key,
            False,
            {
                "seam": SEAM,
                "open_writes": BALANCE,
                "fourth_width": width,
                "scope": "Selected occupied histories only. No statement about echo sensitivity or mechanical interpretation. Finite k permits a smaller remainder.",
            },
            grade=grade,
            fact_id=source,
        )
    causal = pinned(root / "causalrank/audit.json", CAUSAL)
    comparison = pinned(
        ROOT / "work/geodesic_lab/natural/causal_compare.json", CAUSAL_CHECK
    )
    causal_check(causal, comparison)
    hashes["causalrank"] = CAUSAL
    witness = {
        "sweep": causal,
        "comparison": CAUSAL_CHECK,
        "wave": WAVE,
        "rank": BALANCE,
        "chart": hashes["powerchart"],
        "neutral": hashes["neutralband"],
        "scope": "Exact real amplitudes. The clock retains infinite tails. No uniform clearance cost, basin, sender, or physical feedback.",
    }
    add(
        "causalrank",
        RULE,
        REMOTE,
        PHASES,
        SETTLE,
        TERMINAL,
        True,
        witness,
        grade=LAUNCH,
    )
    add(
        "causalrank",
        RULE,
        REMOTE,
        PROFILES,
        "aligned fixed sections as delay grows",
        BRIDGE,
        True,
        dict(
            witness,
            scope="All corrected smooth families required. Apply regularity and spatial hypotheses separately. Patch results require conservation across the patch.",
        ),
        grade="conditional approximation transfer",
    )
    span = pinned(root / "readspan/audit.json", READSPAN)
    readspan_check(span)
    hashes["readspan"] = READSPAN
    add(
        "readspan",
        RULE,
        CONTROL,
        READER,
        WAIT,
        SPAN,
        False,
        {
            "audit": span,
            "seam": SEAM,
            "scope": "State-reading controls. Strict mixed contrast on a selected quartet. No physical charge, sufficient detector, or finite onset inferred.",
        },
        grade=APERTURE,
    )
    # Mixed differences of the reflected readings are basepoint-independent
    # by density. Four walks remove the linear remainder. Only then may the
    # common two-walk phase be dropped from the quadratic differences.
    add(
        "writeforced",
        RULE,
        PREP,
        READINGS,
        TIME,
        DIRECTION,
        False,
        dict(
            detail,
            rank=BALANCE,
            determinants=forced["det"],
            reduction="Reflection squared gives negation plus four walks. Even quadratic differences and odd residual force wing antisymmetry.",
        ),
        grade=GRADE,
    )
    joint = pinned(root / "writejoint/audit.json", JOINT)
    joint_check(box, joint)
    hashes["writejoint"] = JOINT
    for obs, key, value, scope in (
        (
            CONT,
            BAND_ODD,
            False,
            "Some open band around the carrier only. Inverse iteration uses the linear operator, not repeated encounters.",
        ),
        (
            QUAD,
            EXTRA_WEIGHT,
            False,
            "Full spectrum. Baire selection on a direction interval matches exact final powers along a sequence with raywise error control.",
        ),
        (
            QUAD,
            WEIGHTS,
            True,
            "Full spectrum with corresponding intrinsic clock weights.",
        ),
    ):
        add(
            "writejoint",
            RULE,
            PREP,
            obs,
            TIME,
            key,
            value,
            {"certificate": joint, "scope": scope, "chart": hashes["powerchart"]},
            grade=GRADE,
        )
    for obs, key, value in [
        (LIMIT, WRITE, True),
        (LIMIT, MOVIE, False),
        (CHARGE, ODD, False),
    ]:
        add("writebalance", RULE, PREP, obs, TIME, key, value, detail, grade=GRADE)


def review(check):
    result = {
        name: check(RULE, key, obs=obs, prep=prep, grade=GRADE)
        for name, key, obs, prep in [
            ("joint_band", BAND_ODD, CONT, PREP),
            ("joint_extra", EXTRA_WEIGHT, QUAD, PREP),
            ("joint_weights", WEIGHTS, QUAD, PREP),
            (
                "joint_all",
                "reflection-sensitive somewhere on full spectrum",
                CONT,
                PREP,
            ),
            ("joint_cont", EXTRA_WEIGHT, CONT, PREP),
            ("joint_partial", EXTRA_WEIGHT, QUAD, "one smooth ray"),
            ("joint_corr", EXTRA_WEIGHT, "persistent clock-wave correlation", PREP),
            (
                "joint_changed",
                EXTRA_WEIGHT,
                "different joint calibrations before and after",
                PREP,
            ),
            ("forced_odd", DIRECTION, READINGS, PREP),
            ("forced_scales", DIRECTION, "independent scales per wing", PREP),
            ("forced_rays", DIRECTION, "limits only along exact rays", PREP),
            ("forced_joint", DIRECTION, "joint reading across separated wings", PREP),
            ("forced_beam", DIRECTION, READINGS, "restricted packet source"),
            ("forced_discontinuous", DIRECTION, "discontinuous reading", PREP),
            ("forced_even", "nonzero orientation-even reading", READINGS, PREP),
            ("write_area", WRITE, LIMIT, PREP),
            ("write_movie", MOVIE, LIMIT, PREP),
            ("write_odd", ODD, CHARGE, PREP),
            ("write_launch", WRITE, LIMIT, "finite clock plus packet"),
            ("write_probe", WRITE, LIMIT, "odd timing incident"),
            ("write_cross", ODD, "persistent cross-wing terms", PREP),
            (
                "write_singular",
                ODD,
                "singular calibration without continuous leading limit",
                PREP,
            ),
            ("write_even", "nonzero orientation-even form", CHARGE, PREP),
            ("write_fixed", ODD, CHARGE, "one fixed beam"),
        ]
    }
    for name, key, obs, prep in [
        ("seam_excess", EXCESS, NATIVE, PREP),
        (
            "seam_pulse",
            EXCESS,
            "decoupling only for fixed-width translated pulses",
            PREP,
        ),
        ("seam_joint", EXCESS, "persistent mixed term across remote wings", PREP),
        ("seam_beam", EXCESS, NATIVE, "one incident beam"),
        ("seam_finite", "excess at finite amplitude", NATIVE, PREP),
        ("seam_window", EXCESS, NATIVE, "finite native observation"),
        ("seam_odd", EXCESS, NATIVE, "unused timing input"),
    ]:
        result[name] = check(RULE, key, obs=obs, prep=prep, grade=GRADE)
    for name, key, obs, prep, grade in [
        ("causal_open", TERMINAL, PHASES, REMOTE, LAUNCH),
        (
            "causal_transfer",
            BRIDGE,
            PROFILES,
            REMOTE,
            "conditional approximation transfer",
        ),
        (
            "causal_replay",
            BRIDGE,
            "one corrected finite replay",
            REMOTE,
            "conditional approximation transfer",
        ),
        ("causal_inward", TERMINAL, "*", "inward rail on one arm only", LAUNCH),
        ("causal_sender", TERMINAL, "*", "autonomous physical sender", LAUNCH),
        ("causal_generic", TERMINAL, "*", "arbitrary remote perturbations", LAUNCH),
        ("causal_truncated", TERMINAL, "*", "finite ring or truncated clock", LAUNCH),
        (
            "causal_cost",
            "uniform bank size and amplitude in clearance",
            "*",
            REMOTE,
            LAUNCH,
        ),
        ("causal_precision", "distinct binary64 echoes", "*", REMOTE, LAUNCH),
        ("span_short", SPAN, READER, CONTROL, APERTURE),
        ("span_meet", "accuracy once cones meet", READER, CONTROL, APERTURE),
        ("span_global", SPAN, "unpriced nonlinear global readout", CONTROL, APERTURE),
        ("span_prior", SPAN, READER, "prior records encode signs", APERTURE),
        ("span_null", SPAN, "only measurable frequency weights", CONTROL, APERTURE),
        ("span_early", SPAN, READER, "one finite scattering orbit", APERTURE),
        (
            "span_charge",
            "existence of a directional conserved charge",
            READER,
            CONTROL,
            APERTURE,
        ),
        ("stock_bins", AFFINE, BIN, PATCH, BIN_GRADE),
        ("stock_series", AFFINE, ANALYTIC, PATCH, SERIES_GRADE),
        ("stock_jet", JET, FINITE, PATCH, JET_GRADE),
        ("stock_flat", AFFINE, FINITE, PATCH, JET_GRADE),
        ("stock_c2_opp", AFFINE, COMMON + "C2" + OPPOSITE, PATCH, BIN_GRADE),
        ("stock_one_base", AFFINE, ANALYTIC, PREP, SERIES_GRADE),
        (
            "stock_echo",
            "distinct later echo at fixed totals",
            ANALYTIC,
            PATCH,
            SERIES_GRADE,
        ),
        ("stock_moment", AFFINE, "requires a spatial moment norm", PATCH, SERIES_GRADE),
    ]:
        result[name] = check(RULE, key, obs=obs, prep=prep, grade=grade)
    return result
