"""Sharp horizons for ideal count movies. Integer checks verify lower witnesses only."""

from .fabric_freeze import pinned
from .split_count import PIN as SPLIT_PIN
from .stock_filter import require

PIN = "16187413046285ccf06f82f9a9f0c90fe06c91539df05648340329d4686d325e"
WINGS = "5f3b344ffb87deeb7f0b842a89737100fa1aa6e96ecc752506e0b84c7cee28ec"
GRADE = "analytic, spatial density before weak limit, integer sharpness examples"
PREP = "onebath, compact real u in known [−R,R], infinite free W, isolated trials for the whole horizon"
KEY = "sharp last walk for recovery up to independent spatial parity signs"
BINS = "absolute leading split counts at every reachable site"
TOTAL = "absolute leading pooled counts at every reachable site"


def advance(z):
    # Scale by five per walk. Accumulate contributions by outgoing rail.
    out = {}
    for j, (x, y) in z.items():
        for i, a, b in ((j + 1, 3 * x, 4 * x), (j - 1, -4 * y, 3 * y)):
            u, v = out.get(i, (0, 0))
            out[i] = u + a, v + b
    return {i: p for i, p in out.items() if any(p)}


def first(a, b, end, pooled):
    for n in range(end + 1):
        gap = {}
        for j in a.keys() & b.keys():
            x, y = a[j]
            u, v = b[j]
            # Original alternatives are (a+b)/2 and (a-b)/2.
            g = x * u + y * v if pooled else (x + 3 * y) * (u + 3 * v)
            if not pooled:
                require(
                    g + (3 * x - y) * (3 * u - v) == 10 * (x * u + y * v), "split sum"
                )
                if not g:
                    g = (3 * x - y) * (3 * u - v)
            if g:
                gap[j] = g
        if gap:
            return n, gap
        a, b = advance(a), advance(b)
    return None, {}


def witness(row):
    r = row["R"]
    u, v = ({int(j): pair for j, pair in z.items()} for z in row["inputs"])

    def part(sign):
        z = {}
        for j in u.keys() | v.keys():
            x, y = u.get(j, (0, 0))
            l, h = v.get(j, (0, 0))
            p = x + sign * l, y + sign * h
            if any(p):
                z[j] = p
        return z

    a, b = part(1), part(-1)
    require(
        a and b and all(abs(j) <= r and (j + r) % 2 == 0 for j in a.keys() | b.keys()),
        "inequivalent on one parity",
    )
    n, gap = first(a, b, 2 * r + 1, False)
    require(
        n == row["first"] == 2 * r + 1
        and gap == {int(i): g for i, g in row["scaled_gap"].items()},
        "split sharpness",
    )
    out = {"split": [r, n]}
    if r:
        # Close the two-site gap. The two runs can now share an endpoint.
        a = {i + 1: z for i, z in a.items()}
        b = {i - 1: z for i, z in b.items()}
        require(
            min(a) == 1 - r and max(a) == min(b) and max(b) == r - 1, "pooled support"
        )
        m, _ = first(a, b, 2 * r + 1, True)
        require(m == 2 * (r - 1) + 3, "pooled sharpness")
        out["pooled"] = [r - 1, m]
    return out


def load(root, hashes):
    doc = pinned(root / "countrank/audit.json", PIN)
    pinned(root / "twowings/audit.json", WINGS)
    require(
        doc["pins"] == {"twowings": WINGS, "splitcount": SPLIT_PIN}, "rank dependencies"
    )
    hashes.update(countrank=PIN, twowings=WINGS)
    return {
        "examples": [witness(row) for row in doc["rows"]],
        "upper": "Ordered same-parity runs, first outward rail by 2w+2. Split sees co-arrival immediately. Pooled recovers rail squares one walk back by compact differences.",
        "limit": "Worst-case inclusive horizon, no conditioning guarantee or finite trial decoder.",
    }


def cases():
    yield "rank_split", KEY + " is 2R+1", PREP, BINS, GRADE, True
    yield "rank_pool", KEY + " is 2R+3", PREP, TOTAL, GRADE, True


def controls():
    yield "rank_short", KEY + " is 2R+1", PREP, TOTAL, GRADE
    yield "rank_noisy", KEY + " is 2R+1", PREP, BINS, "finite observed counts"
    yield "rank_global", "one global sign suffices", PREP, BINS, GRADE
    yield "rank_partial", KEY + " is 2R+3", PREP, "central pooled counts only", GRADE
