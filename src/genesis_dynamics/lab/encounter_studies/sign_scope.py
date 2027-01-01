"""Separate conditional random graph laws, uniform sign margins and finite controls."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb

from .capacity import C, T
from .collective import GRADE, GRAPH, IID, LIMIT, START
from .fabric_freeze import ROOT, pinned
from .stock_filter import require

PINS = {
    "signalcut": "b1497229edf59c0ce9e9bad235d7c36b2c7fef1992d34b465bee719bc51bc690",
    "realcut": "664f87b2870ea85636c548c0ef2c25779f55f4f2c0b717c223c365e18d1f4820",
    "tableclass": "4649ed050188eefbacbb0609f2ae5afd5e3fbb63722b3d149b4e4c26233a3903",
    "heldports": "e4ca5a6abf4872d6e88a623f04914b5fbe15252492c44e693a068f1e0bdb9d31",
    "quartet": "ab7dd7739d0ef28a9455d1de2a5b1099226f88706b3ed86bc49c7d56bfce6e97",
    "reachsize": "528ceccb09051edcf0a49e2ab981b732d39dea1f2901885cb15b4231bf7664b4",
    "signlaw": "34fd19d1e88c306943cbed87f69f2e880fa6d50e9c7ec0ea0e7c46c36ea5b9d7",
    "signmargin": "5f9a3f1f1d5b4cf04de3fe4483fa28aedf65ddd5e99bc3640df9c0888f39644a",
}
CUBE = "fixed positive magnitudes ≤1, all independent sign choices"
MULTI = (
    "canonical undriven unit rate signed rows, arity ≤3, combined tuple multiplicity ≤8"
)
ACTIVE = "terminal set with magnitudes in [.5,1]"
LIFE = START + ", 0<Pr(magnitude≥u)<1"
CONTROL = "finite archived sample"


def claims():
    yield (
        "signalcut",
        "bit",
        "complete binary transcript including timing and sender",
        "n independent fair setting pairs independent of shared seed, one bit total worst case, block answers",
        "maximum mean CHSH",
        "2+(2/n) E|sum of n independent fair signs|",
        GRADE,
    )
    yield (
        "realcut",
        "grid",
        "binary setting and answer words of length n, common latent S",
        "actual mean CHSH loss ≤(1−1/√2)/2, no transcript premise",
        "2n−H(X,Y|S)+H(U|X,S)+H(V|Y,S)",
        ">.00088987 n bits",
        GRADE,
    )
    yield (
        "realcut",
        "fanout",
        MULTI,
        "fixed wiring and cut schedule, all latent data fixed, writes local to own string, B total directed scalar arrivals per tick, n fixed binary sign reads per side at T with fixed ties",
        "log₂ product of worst opposite-input answer list sizes",
        "≤BT log₂3 + BT(T+1)/2 log₂(8n192^T+3)",
        GRADE,
    )
    yield (
        "realcut",
        "crossing",
        MULTI,
        "fixed cut and wiring, local writes, B directed reals total per tick, fixed sign reads at T, full latent S, mean loss ≤(1−1/√2)/2",
        "2n−H(X,Y|S)+BT log₂3+BT(T+1)/2 log₂(8n192^T+3)",
        ">.00088987 n bits",
        GRADE,
    )
    yield (
        "realcut",
        "fan_sample",
        MULTI,
        "one scalar at 31 fixed thresholds, T=1, 189 exact samples",
        "distinct sign words and binary64 disagreements",
        "63 ternary, 32 binary either fixed tie, 28 of 62 boundary signs disagree",
        CONTROL,
    )
    yield (
        "tableclass",
        "prior",
        MULTI,
        "six layers with joint access, terminal signs from tick 6, common setting-independent prior on 64 deterministic programs",
        "laws with second marginal independent of first setting",
        "all realized, affine dimension 10, ≤11 programs suffice and generically 11 are needed",
        GRADE,
    )
    yield (
        "tableclass",
        "isotropic",
        MULTI,
        "same six layers, fair shared sign and independent reference flip of supplied mean w, |w|<1, fresh draw per pair",
        "minimum deterministic program count and discrete prior entropy for (1+uv wD)/4",
        "4 programs, 1+H₂((1+w)/2) bits",
        GRADE,
    )
    yield (
        "heldports",
        "held",
        MULTI,
        "six layers, prescribed unit sources and positive unit interior, joint access, fair shared sign",
        "all coordinate magnitudes and two terminal marginals",
        "magnitudes >.74305 throughout, sign CHSH 4 and settings-independent raw marginals from tick 6",
        GRADE,
    )
    yield (
        "heldports",
        "forced",
        MULTI,
        "six layers, prescribed unit launch, all input copies of either one setting fixed at zero choice",
        "terminal sign CHSH from tick 6",
        "2",
        GRADE,
    )
    yield (
        "heldports",
        "settle",
        MULTI,
        "six layers, prescribed signs on all unary sources including reference, magnitudes strictly above the unstable unary root and ≤1, arbitrary admissible interior, fair shared sign",
        "limiting terminal marginals",
        "convergence to the same limiting signed states and settings-independent terminal marginals",
        GRADE,
    )
    yield (
        "quartet",
        "rectangle",
        MULTI + ", ≤64 fixed signed terms per row",
        "four settings, even initial sign tables at fixed nonzero magnitudes ≤1, all computed backward contacts including output ≥.7446 in magnitude",
        "sign product across four settings at one output",
        "positive",
        GRADE,
    )
    yield (
        "quartet",
        "wired",
        MULTI,
        "fixed joint access with fair shared sign, donor depths 2 and 6",
        "sign CHSH and exact raw marginal distributions",
        "4 and settings-independent, contact minima >.713 and >.74306 respectively",
        CONTROL,
    )
    yield (
        "reachsize",
        "life",
        GRAPH,
        LIFE,
        "first all-zero tick",
        "log₂ ln N + O(1) with high probability",
        LIMIT,
    )
    yield (
        "reachsize",
        "poisson",
        GRAPH,
        LIFE + ", independent tree survival p_t with Np_t→μ∈(0,∞)",
        "number live at t",
        "converges in distribution to Poisson(μ)",
        LIMIT,
    )
    yield (
        "reachsize",
        "observed",
        GRAPH,
        "4096 iid graphs at N=9955, .75 high else zero",
        "extinct by tick five",
        "1589/4096 observed, independent-tree prediction .367878",
        CONTROL,
    )
    yield (
        "signlaw",
        "sign_path",
        GRAPH,
        ACTIVE,
        "one initial sign reversal at delay d",
        "odd path count changes sign, magnitudes unchanged",
        GRADE,
    )
    yield (
        "signlaw",
        "zero_path",
        GRAPH,
        ACTIVE,
        "one erasure at delay d",
        "any length-d path transmits zero",
        GRADE,
    )
    yield (
        "signlaw",
        "arrival",
        GRAPH,
        IID + ", " + ACTIVE,
        "first erasure arrival",
        "(1+o(1))log₂N for almost all ordered terminal pairs",
        LIMIT,
    )
    yield (
        "signlaw",
        "visible",
        GRAPH,
        IID + ", " + ACTIVE + ", 2^d=o(N)",
        "single sign changes visible at delay d",
        "(1−o(1))2^d at almost all receivers",
        LIMIT,
    )
    yield (
        "signlaw",
        "cut",
        GRAPH,
        IID + ", " + ACTIVE,
        "every split with both sides ≥k/3 of k terminal sites",
        "one direction transmits >k/600 independently controlled signs in one tick",
        LIMIT,
    )
    yield (
        "signlaw",
        "cancellations",
        GRAPH,
        "100 frozen graphs, d=floor(log₂(N)/2)",
        "sign vs erasure sensitivity",
        "2402 of 5847 receivers lose some dependence",
        CONTROL,
    )
    yield (
        "signmargin",
        "degree",
        MULTI,
        CUBE + ", minimum absolute output ≥.4",
        "one-tick Boolean sign",
        "degree ≤2, quadratic rank ≤2 over F₂",
        GRADE,
    )
    yield (
        "signmargin",
        "sharp",
        MULTI,
        CUBE + ", non-affine sign",
        "one-tick minimum absolute output",
        "at most 11/23−τ, attained",
        GRADE,
    )
    for mode, value in (
        ("toggle", "eight sign outputs, sign period divides two, |c′|>.43"),
        ("overwrite", "four sign outputs, |c′|>.47"),
    ):
        yield (
            "signmargin",
            mode,
            MULTI,
            "three-row " + mode + ", |a|,|b|∈[.874,.875], |c|∈[.43,1]",
            "autonomous sign map",
            value,
            GRADE,
        )


def sharp():
    # One of the four distinct supports involves ≥2 inputs. Its coefficient costs ≤8.
    # The two normalized envelopes meet at W=32. The second decreases since C<16.
    edge = F(16) / (C + 32) - T
    require(edge == F(11, 23) - T and C < 16 and edge > F(".4"), "margin crossing")
    for a, b in product((-1, 1), repeat=2):
        v = 8 * (a * a + a + b - a * b)
        require(abs(v) == 16 and (v < 0) == (a == b == -1), "sharp witness")
    return edge


def verify_quartet(doc):
    b = F(doc["b"])
    h = b + T
    g = C / (512 + C)
    u = 1 - T - g
    a = (b / u) ** 3
    delta = a * a * (1 - h) - a * g
    require(
        0 < delta < u - b and (1 - h) * u * u * a * a < (1 + h) * b * b, "donor price"
    )
    gaps = []
    for k in (1, 2, 3):
        positive = 3 * u**k if k < 3 else 2 * u**3 + (u - delta) ** 3
        gap = 4 * h * C - 512 * ((1 - h) * positive - (1 + h) * b**k)
        gaps.append(int(gap * doc["scale"]))
    require(gaps == doc["upper_gap"] and min(gaps) > 0, "rectangle ceiling")
    for name, digest in (
        (
            "donor_ports",
            "72fd22b88bb28455f4e648d9cf92d26952e5853dcde3a52364cd3eb2bd7c19b1",
        ),
        (
            "layer_ports",
            "57b14a6aa6cc1a71f1882d0fe540559dad5d637c0af4fc67d7f2b1ae3ce413ec",
        ),
    ):
        row = pinned(ROOT / "work/geodesic_lab/natural" / (name + ".json"), digest)
        doc["pins"]["engine/" + name + ".json"] = digest
        require(row["score"] == 4 and len(row["cases"]) == 8, "joint cases")
        if "levels" in row:
            values = [v for pair in row["levels"] for v in pair] + [row["output"]]
            targets = [v for pair in doc["layers"] for v in pair] + [doc["out"]]
            require(min(values) > 0.74306, "six layers")
        else:
            values = [float(F(row[key])) for key in ("L", "U", "V")]
            targets = doc["depth_two"]
            require(
                min(values) > 0.713 and F(row["cases"][0]["minimum"][1]) < F(".713"),
                "spent donor",
            )
        require(
            all(
                abs(v - t / doc["scale"]) <= 1.01e-12
                for v, t in zip(values, targets, strict=True)
            ),
            "contact levels",
        )


def verify_held(doc, used):
    from .layer_ports import STAGES

    trace = used["layer_trace.json"]
    require(
        trace["csr"] == used["layer_ports.json"]["csr"]
        and trace["scores"] == [0] * 5 + [4] * 35,
        "held replay",
    )
    require(
        len(trace["cases"]) == 8
        and all(
            len(case) == 40 and min(x[2] for x in case) > 0.74306
            for case in trace["cases"]
        ),
        "global replay minimum",
    )
    # Forcing an entire setting fanout reproduces one of the saved launches.
    for mask in (1, 2):
        for shared, t in product(range(2), range(5, 40)):
            score = 0
            for setting, weight in enumerate((1, 1, 1, -1)):
                c, d = trace["cases"][2 * (setting & mask) + shared][t][:2]
                score += weight * (1 if c * d > 0 else -1)
            require(score == 2, "forced choice")
    r = F(doc["source_floor"])

    def unary(x):
        return 8 * x / (C + 8 * x) - T

    seed = F(1, 10**6)
    require(
        unary(seed / 10) < seed / 10
        and unary(seed) > seed
        and unary(r) > r
        and unary(1) < 1
        and 8 * C / (C + 8 * r) ** 2 < F(".19"),
        "concave source map",
    )
    # Before the source front, all inputs are positive and every cubic has the same sign.
    require(
        all(
            w * r**3 / (C + w * r**3) - T > r
            for w in [512] + [z + 3 * w for z, w in STAGES]
        ),
        "positive interior",
    )

    # Opposite corners remain paired by monotonicity. Round outwards at 96 bits.
    def bound(value, direction):
        scale = direction * (1 << 96)
        return F((scale * value) // 1, scale)

    steps = doc["steps"]
    minimum = [F(1)] * 6
    for i in range(steps):
        ends = [r + (1 - r) * j / steps for j in (i, i + 1)]
        for a, b in (ends, ends[::-1]):
            low = 338 * a * a / (C + 452 * a * a) - T
            high = 414 * b * b / (C + 452 * b * b) - T
            direction = 1 if a < b else -1
            low, high = bound(low, direction), bound(high, -direction)
            minimum[0] = min(minimum[0], low)
            for k, (z, w) in enumerate(STAGES, 1):
                x, y = low**3, high**3
                low = (z * x - 3 * w * y) / (C + z * x + 3 * w * y) - T
                high = ((z + 2 * w) * y - w * x) / (C + (z + 2 * w) * y + w * x) - T
                low, high = bound(low, direction), bound(high, -direction)
                require(0 < low < high < 1, "ordered levels")
                minimum[k] = min(minimum[k], low)
            minimum[-1] = min(
                minimum[-1],
                128 * (3 * high**3 - low**3) / (C + 128 * (3 * high**3 + low**3)) - T,
            )
    require(
        all(
            v >= F(m, doc["scale"]) > F(".74305")
            for v, m in zip(minimum, doc["minima"], strict=True)
        ),
        "all-time bounds",
    )


def verify_tables(doc, used):
    vertices = used["table_ports.json"]["cases"]
    # Four first means, two second means and four cross moments specify all laws.
    rows = []
    choices = set()
    for item in vertices:
        f, v = item["first"], item["second"]
        rows.append([1, *f, *v, *(x * v[k % 2] for k, x in enumerate(f))])
        choices.add((tuple(f), tuple(v)))
    require(len(choices) == len(rows) == doc["programs"] == 64, "programs")
    cols = list(zip(*rows, strict=True))
    require(len(cols) == doc["affine_dimension"] + 1 == 11, "moments")
    for i, a in enumerate(cols):
        for j, b in enumerate(cols):
            require(
                sum(x * y for x, y in zip(a, b, strict=True)) == 64 * (i == j),
                "orthogonal moments",
            )
    # Every context identifies both prior bits. Its entropy lower bound is attained.
    for w in (F(-1), F(-2, 5), F(0), F(1, 2), F(1)):
        for d in (1, -1):
            distribution = {
                (d * s, s * e): (1 + w * e) / 4 for s, e in product((-1, 1), repeat=2)
            }
            require(
                len(distribution) == 4
                and sum(p > 0 for p in distribution.values())
                == (4 if abs(w) < 1 else 2),
                "atoms",
            )
            require(
                all(p == (1 + u * v * w * d) / 4 for (u, v), p in distribution.items()),
                "bias",
            )


def verify_cut(docs, used):
    bit = docs["signalcut"]
    for n, score in enumerate(bit["one_bit"], 1):
        gain = sum(comb(n, j) * abs(2 * j - n) for j in range(n + 1))
        require(
            F(score) == 2 + F(2 * gain, n * 2**n)
            and score == used["bit_budget.json"]["blocks"][str(n)]["one"],
            "one bit",
        )
    doc = docs["realcut"]
    m, z = doc["m"], F(doc["z"])
    weights = Counter()
    for i in range(m + 1):
        weights[min(i, m - i)] += comb(m, i)
    moment = (
        sum(
            a * b * z ** (i * j) for i, a in weights.items() for j, b in weights.items()
        )
        / 4**m
    )
    require(
        doc["moment"][0] <= moment * doc["scale"] <= doc["moment"][1]
        and F(doc["rate"][0], doc["scale"]) > F(".00088987"),
        "grid price",
    )
    fan = doc["fan"]
    sample = used["scalar_fan.json"]["samples"]
    words = {s["exact"] for s in sample}
    require(
        [len(words), *(len({w.replace("0", tie) for w in words}) for tie in "-+")]
        == fan["words"]
        and Counter(s["kind"] for s in sample) == fan["counts"],
        "fan",
    )
    misses = [s for s in sample if s["float"] != s["exact"]]
    require(
        len(misses) == fan["tie_mismatch"]
        and all(s["kind"] == "boundary" for s in misses),
        "ties",
    )
    for t, n, cap, floor in doc["excluded_powers_of_two"]:
        require(
            cap == 2 * t + t * (t + 1) // 2 * (8 * n * 192**t + 2).bit_length()
            and cap < floor == 889 * n // 10**6,
            "one crossing",
        )


def verify():
    docs = {
        k: pinned(ROOT / "work/geodesic_correspondence" / k / "audit.json", v)
        for k, v in PINS.items()
    }
    used = {}
    for doc in docs.values():
        for path, digest in doc["pins"].items():
            if path in (
                "quartet/audit.json",
                "heldports/audit.json",
                "signalcut/audit.json",
            ):
                require(digest == PINS[path.split("/")[0]], "child receipt")
                continue
            key = path.removeprefix("engine/")
            if key not in used:
                used[key] = pinned(ROOT / "work/geodesic_lab/natural" / key, digest)
    verify_quartet(docs["quartet"])
    verify_held(docs["heldports"], used)
    verify_tables(docs["tableclass"], used)
    verify_cut(docs, used)
    counts = used["sink_count.json"]["rows"]
    require(
        Counter(str(x["at5"]) for x in counts) == docs["reachsize"]["counts"]
        and Counter(str(x["T"]) for x in counts) == docs["reachsize"]["times"],
        "survivors",
    )
    rows = used["sink_time.json"]["reach"]
    pairs = sum(x["size"] ** 2 for x in rows)
    changes = [
        (a, b)
        for x in rows
        for a, b in zip(x["zero_receiver"], x["sign_receiver"], strict=True)
    ]
    require(
        [
            len(rows),
            pairs,
            pairs - sum(x["by_depth"] for x in rows),
            pairs - sum(sum(x["at_depth_per_source"]) for x in rows),
            max(x["all_at"] for x in rows),
            len(changes),
            sum(a for a, b in changes),
            sum(b for a, b in changes),
            sum(a > b for a, b in changes),
            sum(b == 0 for a, b in changes),
        ]
        == docs["signlaw"]["all"],
        "sign census",
    )
    pulses = used["sink_pulses.json"]
    require(
        [
            len(pulses),
            sum(len(p["sources"]) for p in pulses),
            sum(p["cancelled"] for p in pulses),
        ]
        == docs["signlaw"]["native"],
        "native pulses",
    )
    margin = docs["signmargin"]
    require(
        sharp() == F(margin["canonical"]) and margin["cubic_census"] == [128, 128],
        "sign ceiling",
    )
    for k, (lower, n, delta) in margin["rows"].items():
        native = used["sign_gate.json"][k]
        require(
            n == native["distinct"]
            and F(lower) == min(map(F, native["bound"]))
            and delta > 0.5,
            "autonomous contrast",
        )
    return docs


def register(add, hashes):
    docs = verify()
    hashes.update(PINS)
    for key, name, r, p, o, k, g in claims():
        span = (
            "large N"
            if g == LIMIT
            else "fixed experiment"
            if g == CONTROL
            else "as specified"
        )
        add(
            key,
            r,
            p,
            o,
            span,
            k,
            True,
            {
                "pins": docs[key]["pins"],
                "limit": "Joint setting access. No Bell locality, internal privacy or transient equality after perturbation."
                if key in ("heldports", "tableclass")
                else "No finite Poisson accuracy, general graph geometry or full-state recurrence inferred.",
            },
            grade=g,
            fact_id="sign_" + name,
        )


def review(check):
    out = {
        "sign_" + name: check(r, k, prep=p, obs=o, grade=g)
        for _, name, r, p, o, k, g in claims()
    }
    for name, p in (
        ("life", "all below u"),
        ("poisson", "fixed finite N"),
        ("visible", "depth unrestricted"),
        ("cut", "correlated wiring"),
        ("sharp", "correlated signs"),
        ("toggle", "arbitrary magnitudes"),
        ("rectangle", "terminal margin only"),
        ("wired", "spatially separated local access"),
        ("held", "arbitrary initial interior"),
        ("settle", "at unstable unary root"),
        ("forced", "one input copy fixed"),
        ("bit", "free timing channel"),
        ("grid", "ignore seed correlation deficit"),
        ("fanout", "arbitrary real decoder"),
        ("crossing", "initial joint writes"),
        ("prior", "no joint setting access"),
        ("isotropic", "reuse one draw across histories"),
    ):
        _, _, r, _, o, k, g = next(row for row in claims() if row[1] == name)
        out["wrong_sign_" + name] = check(r, k, prep=p, obs=o, grade=g)
    return out
