"""Exact native cross-checks for the GENESIS branches, phase and current proofs."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
import re

from genesis_dynamics.lab.kernel import law
from genesis_dynamics.lab.runtime import require

C = Q(16, 11)
TAU = Q(1, 2**20)
U = (10-C-10*TAU)/36
R = U/2+5*TAU/2


def compile_rows(rows):
    csr = law.compile_incoming_to_csr(len(rows), rows)
    law.ConstraintAuditor.audit(csr, strict=True)
    return lambda v: list(law.step_exact_fraction(csr, v))


def branches():
    row = [(1, 4, (i,)) for i in range(6)]
    row += [(-1, 8, pair) for pair in combinations_with_replacement(range(6), 2)]
    apply = compile_rows([row]*6)
    for x in (0, Q(1, 50), Q(9, 100), Q(1, 7), Q(-1, 11)):
        v = (24*x-168*x*x)/(C+24*abs(x)+168*x*x)
        y = max(0, v-TAU)-max(0, -v-TAU)
        require(apply([x]*6) == [y]*6, "synchronized map")
        if 0 < x < Q(1, 7):
            require(y > Q(1, 7), "coverage")
    print("Branch endpoints and signed reduction PASS")


def phase():
    # Parse only the wiring, compute the two expected stages independently.
    path = Path(__file__).resolve().parents[1]/"_lean"
    src = (path/"RotationLaws.lean").read_text(encoding="utf8")
    raw = src.split("def rows :", 1)[1].split("def net", 1)[0]
    terms = re.findall(r"⟨\.(pos|zero|neg),(\d+),\[([0-9,]+)\]⟩", raw)
    require(len(terms) == 4*(16+22), "row count")
    rows = []
    for count, copies in ((16, 2), (22, 4)):
        for _ in range(4):
            row = [({"pos": 1, "zero": 0, "neg": -1}[s], int(m), tuple(map(int, ids.split(","))))
                   for s, m, ids in terms[:count]]
            terms = terms[count:]
            rows.extend([row]*copies)
    apply = compile_rows(rows)

    def expand(u, v):
        return [a for z, n in ((u, 2), (v, 4)) for a in z for _ in range(n)]

    u, v = ([Q(int(j), 100) for j in t] for t in ((25, 5, 15, 15), (5, 1, 3, 3)))
    seed = expand(u, v)
    for _ in range(5):
        a, b, c, d = u
        x, y = a-b, c-d
        m, h, k = 3*(x*x+y*y), 2*(x*x-y*y), 4*x*y
        den = C+5*(a+b)**2+5*(c+d)**2+4*(a+b)*(c+d)
        actual = apply(expand(u, v))
        u, v = ([32*j/(C+32*sum(v))-TAU for j in v],
                [j/den-TAU for j in (m+h, m-h, m+k, m-k)])
        require(actual == expand(u, v), "rotation reduction")
    # Enclose every independent input in a 24-dimensional open neighborhood.
    eps = Q(1, 10000)
    low, high = [], []
    for row in rows:
        n0 = n1 = 0
        d0 = d1 = C
        for sign, weight, ids in row:
            lo = hi = weight
            for i in ids:
                lo *= seed[i]-eps
                hi *= seed[i]+eps
            n0 += min(sign*lo, sign*hi)
            n1 += max(sign*lo, sign*hi)
            d0 += lo
            d1 += hi
        require(n0 > 0, "positive numerator")
        low.append(n0/d1-TAU)
        high.append(n1/d0-TAU)
    for s, minimum, frac in ((slice(0, 8, 2), Q(1, 10), Q(1, 10)),
                             (slice(8, 24, 4), Q(1, 100), Q(1, 5))):
        a, b, c, d = low[s]
        e, f, g, h = high[s]
        rmin = a-f
        rmax = e-b+max(g-d, h-c)
        require(rmin > minimum and min(a, b, c, d) > frac*rmax
                and max(e+f, g+h) < 2*rmin, "entry box")
    print("Rotation PASS, 480 terms, five exact ticks and rational entry box")


def ring(n):
    rows = []
    for i in range(n):
        # For each output the same 12 input weights contribute to the
        # denominator, including all numerator-silent terms.
        for j in range(3):
            for _ in range(2):
                for s in (1, -1):
                    row = []
                    for k, offset in enumerate((0, -1, 1)):
                        signs = (
                            ((1, 1, s, -s), (0,)*4, (0,)*4),
                            ((1, 1, 0, 0), (s, -s, 0, 0), (-s, s, -s, s)),
                            ((1, 1, 0, 0), (s, -s, s, -s), (s, -s, 0, 0)),
                        )[j][k]
                        weights = (6, 2, 5, 5) if k == 0 else (3, 3, 1, 1)
                        for t in range(4):
                            row.append((signs[t], weights[t], (12*((i+offset) % n)+4*k+t,)))
                    rows.append(row)
    return compile_rows(rows)


def encode(z, u=U, r=R):
    return [u+s*d for x, y in z for d in (r, x, y) for _ in range(2) for s in (1, -1)]


def observe(z):
    e = p = power = flux = stress = 0
    for i, (x, y) in enumerate(z):
        l, r = z[i-1], z[(i+1) % len(z)]
        dx, dy = (Q(3, 10)*(b-a) for a, b in zip(l, r))
        tx, ty = -dx-Q(4, 5)*r[1], dy+Q(4, 5)*l[0]
        hx = (tx**2+dx**2+Q(16, 25)*x*x)/2
        hy = (ty**2+dy**2+Q(16, 25)*y*y)/2
        k = -tx*dx+ty*dy
        require(hx+hy-k == Q(8, 25)*(x*x+y*y+l[0]**2+r[1]**2), "trace")
        stress += k
        power += x*x+y*y
        flux += hx-hy
        e += tx*tx+ty*ty
        p -= tx*dx+ty*dy
    require(p == flux and e-stress == Q(16, 25)*power and e*stress >= p*p, "flux")
    return power, e, p


def carry():
    require(C+34*U+4*R == 10 and (8*U+4*R)/10-TAU == U, "pedestal")
    z = [(Q(i, 200), Q(i*i-4, 200)) for i in range(-3, 4)]
    apply = ring(len(z))
    initial = observe(z)
    require(initial[0] <= Q(1, 100), "energy guard")
    wrong = (10-C)/34
    require(apply(encode(z, wrong, wrong/2+5*TAU/2))[0] != wrong+wrong/2+5*TAU/2,
            "missing pedestal load")
    for _ in range(21):
        raw = apply(encode(z))
        z = [((3*l[0]-4*r[1])/5, (4*l[0]+3*r[1])/5)
             for l, r in zip(z[-1:]+z[:-1], z[1:]+z[:1])]
        require(raw == encode(z) and observe(z) == initial, "exact current")
    amp = Q(3, 100)
    uniform = [(2*amp, amp)]*4
    plus = [(2*amp*i, amp*i) for i in (1, 1, -1, -1)]
    minus = [(-y, x) for x, y in plus]
    n = observe(plus)[0]
    require(observe(plus) == (n, n, 3*n/5) and observe(minus) == (n, n, -3*n/5)
            and observe(uniform) == (n, 16*n/25, 0), "source blindness")
    print("Exact carry, stress, 21 updates and speed equality PASS", initial)


def resonance():
    for g in (0, 7, 8):
        u = (10-C-10*TAU)/(54 if g else 36)
        v = (6*u+10*TAU-4*g*u*u)/(2*g) if g else R
        b = 2*g if g else 4
        scale = (2 if g else 1)*v/10

        def determinant(r):
            d = (32+8*g*u if g else 18)+8*((r+2+1/r)/Q(9, 25)-2)
            x = ((4+8*g*u if g else 8)-(u+TAU)*d)/10
            y = (1-u-TAU)*b/10
            z, w = -scale*d, 1-scale*b
            c, t = 1-r*w, r*z
            require(d*c+b*t == d*(1-r), "nonzero forcing")
            require(r*(z*c+w*t) == t, "second row")
            return c-r*(x*c+y*t)

        lo, hi = Q(1), Q(2)
        for _ in range(64):
            mid = (lo+hi)/2
            if determinant(mid) > 0:
                lo = mid
            else:
                hi = mid
        require(determinant(lo) > 0 > determinant(hi), "resonant root")
        print("determinant PASS", g, float(lo), hi-lo)


def budgets():
    # Equal-power comparisons with the two opposite spatial parities.
    for m in (-1, 1):
        for g in (7, 8):
            for h in (Q(0), Q(1, 8), Q(1)):
                b = 8+2*m*h
                norm = 36+b*b
                for p in (Q(9, 100), Q(1, 10)):
                    d = C+(48+8*h)/4+g*(Q(1, 4)+2*p*p)
                    for x, y in ((Q(3, 50), Q(4, 50)), (Q(1, 10), Q(0))):
                        k = x*x+y*y
                        field = max(Q(0), (2*h+16*k)/(C+2*h+2)-TAU)
                        for c in (-1, 1):
                            x1 = (6*x-b*c*y)/d
                            y1 = (b*x+6*c*y)/d
                            k1 = x1*x1+y1*y1
                            require(k1 == k*norm/d**2, "reference gain")
                            require(field+32*k1 <= Q(4, 5)*(h+32*k), "comparison contraction")
                            require((x*y1-c*y*x1)*d == b*k, "determinant angle")
    print("Matched comparison and reference gain checks PASS")


def normalized():
    """Independent rational corner and orientation checks on reduced rows."""
    from itertools import product
    bounds = (Q(1, 10), Q(3, 20))
    ratios = (Q(1199, 1000), Q(121, 100))
    for p, q, r, a, b, t, w in product(bounds, bounds, bounds, ratios, ratios, ratios, (0, 1)):
        u = r*t
        d = C+152*p*a*q*b+8*w*u*u
        rn = 40*p*q/d
        for power in (0, r*r/25):
            un = (48*p*q+4*w*power)/d-TAU
            require(bounds[0] <= rn <= bounds[1] and ratios[0]*rn <= un <= ratios[1]*rn,
                    "product box")
        for h in (Q(0), Q(1, 65536), Q(3, 4), Q(1)):
            den = C+50*u*(1+h*h)+40*u*h
            rn = 10*r*(1+h*h)/den
            un = 12*r*(1+h*h)/den-TAU
            require(bounds[0] <= rn <= bounds[1] and ratios[0]*rn <= un <= ratios[1]*rn,
                    "field box")
            x, y = r/8, -r/7
            xn = 10*((1-h*h)*x-2*h*y)/den
            yn = 10*(2*h*x+(1-h*h)*y)/den
            require((xn*xn+yn*yn)*r*r == (x*x+y*y)*rn*rn, "normalized field")
    for g, c, d, e in product(range(-1, 2), range(-2, 3), range(-1, 2), range(-1, 2)):
        good = 2*d+c*c == 2*g and c*e == 0 and d*d+e*e == g*g
        expected = (c == e == 0 and d == g) or (abs(c) == 2 and g == 1 and d == -1 and e == 0)
        require(good == expected, "coefficient alternatives")
    # A shear fixes powers on the horizontal and one other projective line only.
    for x, y in ((1, 0), (1, -2), (0, 1)):
        require(((x+y)**2+y*y == x*x+y*y) == (x != 0), "two directions insufficient")
    print("Normalized banks and coefficient selection PASS")


def flash():
    """Short exact stencils with no wrap contact and an externally supplied turn."""
    def totals(entries):
        z = [(Q(0), Q(0))]*13
        for i, x, y in entries:
            z[i] = (Q(x), Q(y))
        return observe(z)

    columns = (totals([(0, 1, 0)]), totals([(0, 0, 1)]),
               tuple(t/2 for t in totals([(0, 1, 0), (2, 1, 0)])))
    require(columns == ((1, Q(82, 100), Q(18, 100)), (1, Q(82, 100), -Q(18, 100)),
                        (1, Q(73, 100), Q(9, 100))), "remote columns")
    for h in (TAU*Q(201, 10000), Q(1, 15), Q(1)):
        co, si = (1-h*h)/(1+h*h), 2*h/(1+h*h)

        def shift(x, y):
            old = totals([(-1, x, y)])
            new = totals([(-2, -4*y/5, 3*y/5), (0, (3*co-4*si)*x/5, (4*co+3*si)*x/5)])
            require(old[0] == new[0], "turn changed power")
            return new[1]-old[1], new[2]-old[2]

        for p in (Q(-1, 20), Q(0), Q(1, 25)):
            q, eps = Q(-1, 25), Q(1, 100)
            # Centered differences are exact on this quadratic family.
            def slope(dx, dy):
                top, bot = shift(p+dx, q+dy), shift(p-dx, q-dy)
                return tuple((a-b)/(2*eps) for a, b in zip(top, bot))

            a, b = slope(eps, 0)
            c, d = slope(0, eps)
            target = 216*h*h*(2*h*h-3*h-2)*p*p/(625*(1+h*h)**3)
            require(a*d-b*c == target and (target < 0) == bool(p), "turn rank")
    print("Exact flash Jacobian and three compensation columns PASS")


def passive():
    # The same point output must pass every test with independent spectators.
    x = Q(1, 100), -Q(1, 200)
    w = tuple(Q(82, 9)*a for a in x)

    def energy(v):
        z = [(Q(0), Q(0))]*9
        z[0] = v
        z[-2] = z[2] = tuple(a/2 for a in w)
        n, e, _ = observe(z)
        cross = sum(a*c+b*d for (a, b), (c, d) in zip(z, z[2:]+z[:2]))
        require(e == Q(41, 50)*n-Q(9, 50)*cross, "free cross")
        return e

    for y in (x, (Q(0), Q(0)), (-x[1], x[0]), tuple(a/2 for a in x)):
        cost = Q(41, 50)*sum((a-b)**2 for a, b in zip(x, y))
        require(energy(y)-energy(x) == cost and (cost > 0) == (x != y), "spectator")
    # A noncompact score-zero direction is allowed by the tensor proof.
    # Every single factor has one strictly highest-score shift.
    for axis in (1, 2):
        for diff in (False, True):
            stencil = {}
            for k, weight in ((axis, -1), (0, 1)) if diff else ((axis, 1),):
                for offset, scale in ((0, 82), (2, -9), (-2, -9)):
                    key = tuple(offset if j == k else 0 for j in range(3))
                    stencil[key] = stencil.get(key, 0)+weight*scale
            levels = sorted(j+k-2*i for (i, j, k), value in stencil.items() if value)
            require(levels[-1] == (4 if diff else 2) and levels[-1] > levels[-2], "corner")
    print("Passive spectators and four exposed tensor stencils PASS")


if __name__ == "__main__":
    branches()
    phase()
    carry()
    resonance()
    budgets()
    normalized()
    flash()
    passive()
