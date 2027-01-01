"""Independent receiver-side enclosure of the 19424 probe timing table.

Run directly. Optional argument is a readout.json for receipt comparison.
The box applies separately to each of the sixteen nonzero coordinates.
"""
from collections import defaultdict
from fractions import Fraction as Q
from pathlib import Path
import json
import re
import sys

from genesis_dynamics.lab import momentum as m
from genesis_dynamics.lab.runtime import require

S = 1 << 1024
TAU = S >> 20
ZERO = (0, 0)


def seed(at, mask):
    lo = int((Q(".8835465099212566") - Q("1e-11")) * S)
    hi = int((Q(".8835465099212568") + Q("1e-11")) * S) + 1
    return {(at+j//4, j % 4): (-hi, -lo) if mask >> j & 1 else (lo, hi)
            for j in range(8)}


def product(a, b):
    p, q = a
    r, s = b
    corners = (p*r, p*s, q*r, q*s)
    return min(corners), max(corners)


def shrink(q):
    return max(0, q-TAU) + min(0, q+TAU)


def rows():
    out = defaultdict(list)
    for term in m.stencil():
        require(term.mult == 8 and len(term.offsets) == 3, "stencil changed")
        src = tuple((d[0], k) for d, k in zip(term.offsets, term.src_species))
        require(max(i for i, _ in src)-min(i for i, _ in src) == 1, "bond")
        out[term.dst_species].append((term.sign, *src))
    return out


def advance(z, stencil):
    # Keep products in S^3 units through division. The receiver increases
    # in its positive load and decreases in its negative load.
    out = {}
    occupied = {x for x, _ in z}
    targets = {x+d for x in occupied if x+1 in occupied for d in (-1, 0, 1, 2)}
    for i in targets:
        for k, terms in stencil.items():
            p = q = n = r = 0
            for sign, a, b, c in terms:
                u = z.get((i+a[0], a[1]))
                if u is None:
                    continue
                v = z.get((i+b[0], b[1]))
                w = z.get((i+c[0], c[1]))
                if v is None or w is None:
                    continue
                low, high = product(product(u, v), w)
                if sign < 0:
                    low, high = -high, -low
                p += max(low, 0)
                q += max(high, 0)
                n += max(-high, 0)
                r += max(-low, 0)
            lo = shrink(88*S*(p-r)//(16*S**3+88*(p+r)))
            hi = shrink(-((88*S*(n-q))//(16*S**3+88*(q+n))))
            require(lo <= hi, "invalid interval")
            if (lo, hi) != ZERO:
                out[i, k] = lo, hi
    return out


def timing(mask, gap, stencil):
    z = seed(0, 177) | seed(2+gap, mask)
    for t in range(1, 18):
        z = advance(z, stencil)
        if not z:
            return t
        require(any(max(a, -b)*10**7 > S for a, b in z.values()), "ambiguous survival")
    return 18


def record(stencil):
    # First shared receiver at anchor difference three. Test both
    # orientations directly, without using reflection or global negation.
    for a, b, left, right in ((78, 17, 452, 455), (238, 27, 455, 458)):
        z = seed(left, a) | seed(right, b)
        for _ in range(11):
            require(any(max(l, -h) > 0 for l, h in z.values()), "early silence")
            z = advance(z, stencil)
        require(not z, "residual after eleven ticks")
    # A surviving 27 stays on the isolated branch. The interval hull
    # below is for the test box only, not a general stability theorem.
    for a, b, dx in ((17, 238, 0), (238, 17, 0), (27, 27, -1), (78, 78, 1)):
        out = advance(seed(0, a), stencil)
        expected = seed(dx, b)
        require(out.keys() == expected.keys(), "isolated support")
        for site, (lo, hi) in out.items():
            lower, upper = expected[site]
            require(lower <= lo <= hi <= upper, "isolated enclosure")
    print("Record write and read erasure at 11 plus isolated phases PASS")


def lean_table():
    path = Path(__file__).resolve().parents[1] / "_lean/ProbeLaws.lean"
    src = path.read_text(encoding="utf8")
    body = src.split("def observed ", 1)[1].split("/--", 1)[0]
    tokens = iter(re.findall(r"m < (\d+)|\((\d+),(\d+)\)", body))

    def parse():
        boundary, x, y = next(tokens)
        if not boundary:
            return lambda _: (int(x), int(y))
        left, right = parse(), parse()
        return lambda v: (left if v < int(boundary) else right)(v)

    row = parse()
    require(next(tokens, None) is None, "unread timing data")
    return {(a, g): t for a in range(256) for g, t in enumerate(row(a)) if t}


def check(path=None):
    table = lean_table()
    prev = {seq[(i+1) % len(seq)]: (a, dx[i])
            for seq, dx, _ in m.DATA["cycles"] for i, a in enumerate(seq)}
    ports = {(a, g) for a, (_, j) in prev.items() for g in (0, 1) if j < g}
    require(set(table) == ports and len(table) == 136 and
            len({a for a, _ in ports}) == 72, "port coverage")
    mirror = lambda a: a//16 + 16*(a % 16)
    for a, (before, step) in prev.items():
        require(prev[mirror(a)] == (mirror(before), -step), "reflected edge")
    # Equal positive magnitudes in [0.88, 0.89] evolve by an increasing
    # map. Propagate a whole interval before the first timing experiment.
    lo = int(Q(".88")*S)
    hi = int(Q(".89")*S) + 1
    for t in range(211):
        if t == 210:
            a, b = seed(0, 0)[0, 0]
            require(a <= lo <= hi <= b, "box entry")
        lower = shrink((176*S*lo**3)//(16*S**3+176*lo**3))
        upper = shrink(-((-176*S*hi**3)//(16*S**3+176*hi**3)))
        require(lo <= lower <= upper <= hi, "nested free box")
        lo, hi = lower, upper
    if path:
        receipt = json.loads(Path(path).read_text(encoding="utf8"))
        require(table == {(a, g): t for a, g, t in receipt["table"]}, "receipt")
    stencil = rows()
    record(stencil)
    for key, t in table.items():
        require(timing(*key, stencil) == t, f"mismatch at {key}")
    _, st = m.build()
    for mask in (177, 78):
        z = m.seed(mask, x=10) + m.seed(27, x=13)
        one = st.step(z.ravel()).reshape(z.shape)
        two = st.step(one.ravel())
        require((one[12, 0] < 0) == (mask == 177), "contact")
        require(bool(two.any()) == (mask == 177), "second step")
    print("136 timing rows on 72 masks and prepared contact PASS")


if __name__ == "__main__":
    check(*sys.argv[1:])
