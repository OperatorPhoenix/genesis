"""Exact direct checks for the free stream and finite-window GENESIS laws."""
from fractions import Fraction as F
from itertools import product

from .check_rails import encode, observe, ring
from genesis_dynamics.lab.runtime import require


def streams(z, sign):
    rails = []
    for l, r in zip(z[-1:]+z[:-1], z[1:]+z[:1]):
        dx, dy = ((b-a)/2 for a, b in zip(l, r))
        tx, ty = -F(3, 5)*dx-F(4, 5)*r[1], F(3, 5)*dy+F(4, 5)*l[0]
        rails.append(tuple(((t-sign*d)**2+F(4, 25)*(x+y)**2)/2
                           for t, d, x, y in zip((tx, ty), (dx, dy), l, r)))
    rho = [x+y for x, y in rails]
    flux = [r[0]-s[1] for r, s in zip(rails, rails[1:]+rails[:1])]
    n, e, p = observe(z)
    require(min(min(r) for r in rails) >= 0, "negative rail")
    require(sum(rho) == e+sign*F(5, 3)*p, "stream total")
    require(sum(flux) == p+sign*F(5, 3)*(e-F(16, 25)*n), "stream flux")
    require(abs(sum(flux)) <= F(3, 5)*sum(rho), "mean speed")
    return rho, flux


def sample():
    z = [(F(0), F(0))]*29
    z[12:16] = [(F(i, 200), F(3-i, 250)) for i in (2, -1, 4, -2)]
    apply = ring(len(z))
    n, e, p = observe(z)
    k = e-F(16, 25)*n
    gram = e*k-p*p
    require(gram > 0 and n < F(1, 100), "strict edge")
    records = []
    old = None
    for _ in range(10):
        pair = [streams(z, sign) for sign in (-1, 1)]
        if old:
            for (before, flow), (after, _) in zip(old, pair):
                for i in range(len(z)):
                    require(after[i]-before[i] == flow[i-1]-flow[i], "local continuity")
                require(sum(after[9:15])-sum(before[9:15]) == flow[8]-flow[14], "boundary")
        # The two-stream average improves energy by a discrete Laplacian.
        power = [x*x+y*y for x, y in z]
        density = [(pair[0][0][i]+pair[1][0][i])/2 -
                   F(4, 25)*(power[i-1]+power[(i+1) % len(z)]-2*power[i])
                   for i in range(len(z))]
        mean = sum(i*v for i, v in enumerate(density))
        records.append(e*sum(i*i*v for i, v in enumerate(density))-mean*mean)
        old = pair
        raw = apply(encode(z))
        z = [((raw[12*i+4]-raw[12*i+5])/2, (raw[12*i+8]-raw[12*i+9])/2)
             for i in range(len(z))]
        require(encode(z) == raw and observe(z) == (n, e, p), "native step")
    require(all(a-2*b+c == 2*gram for a, b, c in zip(records, records[1:], records[2:])),
            "variance growth")
    for sign in (-1, 1):
        line = [(F(t, 100), -F(3+5*sign, 400)*t) for t in (1, 1, -1, -1)]
        require(not any(streams(line, sign)[0]), "vanishing stream")
    print("Free boundary, sharp streams and virial PASS", gram)


def coverage():
    def gate(l, a, c, b, r):
        return c if l != r else l ^ a ^ b

    sizes = []
    for span in range(1, 13):
        words = set()
        for z in product((0, 1), repeat=span+3):
            if sum(z[:4]) % 2 and sum(z[-4:]) % 2:
                words.add(tuple(gate(*z[i:i+5]) for i in range(span-1)))
        sizes.append(len(words))
    require(sizes == [2**i for i in range(11)]+[2024], "coverage")
    require(tuple(map(int, "00000100000")) not in words, "missing word")
    print("Raw stencil endpoint coverage PASS", sizes)


def wedge():
    for j in range(202):
        bound = max(F(1, 3), 1-F(j, 300))
        for r in (F(1, 10), F(3, 20)):
            u = F(1199, 1000)*r
            field = (2*bound+16*r*r)/(F(16, 11)+2*bound+32*u*u)
            require(field < bound-F(1, 300), "barrier")
    for h in (F(0), F(33, 100), F(1, 3)):
        diag = (3*(1-h*h)-8*h)/(5*(1+h*h))
        require((diag >= F(1, 200)) == (h < F(1, 3)), "mirror boundary")
    print("Field cap endpoints and singular mirror control PASS")


def tail():
    # Coefficient pairs in the basis 1, c with c² = (5/3)c − 1/2.
    def scale(z, s):
        return [(a*s, b*s) for a, b in z]

    def add(x, y):
        return [(a+c, b+d) for (a, b), (c, d) in zip(x, y)]

    def times_c(z):
        return [(-b/2, a+F(5, 3)*b) for a, b in z]

    def delay(z):
        return scale(z[-1:], -1)+z[:-1]

    def advance(z):
        return z[1:]+scale(z[:1], -1)

    def transfer(z):
        return times_c(add(delay(z), advance(z)))

    def second(z):
        return scale(add(delay(z), scale(transfer(z), -F(3, 5))), F(5, 4))

    for basis in range(4):
        v = [(F(i == basis), F(0)) for i in range(4)]
        for _ in range(8):
            m = transfer(v)
            y = second(m)
            require(transfer(m) == scale(times_c(times_c(v)), 2), "tail ratio")
            require(m == delay(add(scale(v, F(3, 5)), scale(y, -F(4, 5)))), "tail x")
            require(second(v) == delay(add(scale(v, F(4, 5)), scale(y, F(3, 5)))), "tail y")
            v = m
    print("Four anti-periodic basis profiles, eight tail links PASS")


def bath():
    tau = F(1, 2**20)
    h = F(1)
    for tick in range(342):
        if tick >= 180:
            require(h <= F(1, 10), "cooling")
        if tick >= 341:
            require(h == 0, "field reset")
        u = F(1199, 1000) * (F(1, 8) if tick >= 181 else F(1, 10))
        h = max(0, (2*h+tau/2)/(F(16, 11)+2*h+32*u*u)-tau)
    # The inverse acts on each spatial parity separately.
    def kernel(j):
        return F(5, 4)*F(1, 9)**abs(j)

    for j in range(-30, 31):
        require(82*kernel(j)-9*(kernel(j-1)+kernel(j+1)) == 100*(j == 0), "inverse")
    require(F(6, 25)*(kernel(0)-kernel(1)) == F(4, 15), "velocity off diagonal")
    print("Weak load envelope and velocity kernel PASS")


def scatter_window():
    """Integer matrix replay. T translates by two sites on a periodic line."""
    def test(m, size):
        n = (m+1)//2
        # D = U-I for a sign reversal on the first m positions.
        def d(i, j):
            return -2*int(i % size == j % size < m)

        def comm(i, j):
            return d(i-2, j)+d(i+2, j)-d(i, j+2)-d(i, j-2)

        return all(d(i, j) == sum(comm(i-2*(a+b+1), j+2*(b-a))
                                   for a in range(n) for b in range(n))
                   for i in range(m) for j in range(size))

    for m in range(1, 13):
        require(test(m, 3*m+2), "separated translates")
    require(not test(4, 8), "second translate must not wrap")
    print("Projected double sum and wraparound control PASS")


def transfer_port():
    """Reconstruct outgoing traces and check flux with a cyclic quarter turn."""
    xs, vs = [None]*4, []
    ps = [(2, 1), (0, 3), (2, -3), (-2, -2)]
    ys = [(-2, 1), (3, 0), (1, 3), (1, 0)]

    def power(z):
        return sum(a*a for a in z)

    for i, h in enumerate([F(0), F(1, 8), F(1, 4), F(1, 3)]):
        c = (3*(1-h*h)+8*h)/(5*(1+h*h))
        s = (4*(1-h*h)-6*h)/(5*(1+h*h))
        j = (i+1) % 4
        qy = (-ys[j][1], ys[j][0])
        v = tuple((y-s*p)/c for y, p in zip(qy, ps[i]))
        qx = tuple((p-s*y)/c for p, y in zip(ps[i], qy))
        require(all(c*p-s*w == x and s*p+c*w == y
                    for p, w, x, y in zip(ps[i], v, qx, qy)), "port sign or time error")
        xs[j] = (qx[1], -qx[0])
        vs.append(v)
    require(sum(map(power, ps))-sum(map(power, ys)) ==
            sum(map(power, xs))-sum(map(power, vs)), "periodic port flux")
    for u, v in zip(xs, vs):
        a, b = power(u), power(v)
        plus = power([x+y for x, y in zip(u, v)])
        minus = power([x-y for x, y in zip(u, v)])
        require(((a-b)/(a+b))**2+((plus-minus)/(plus+minus))**2 <= 1, "marker")
    print("Exact quarter-turn port and twin markers PASS")


def eight_slots():
    def shift(x, t):
        return x[t:]+x[:t]

    for j in range(8):
        x = [F(i == j) for i in range(8)]
        a, b, d = zip(*[((p+q+r+s)/4, (p-r)/2, (p-q+r-s)/4)
                        for p, q, r, s in zip(x, shift(x, 2), shift(x, 4), shift(x, 6))])
        require([sum(z) for z in zip(a, b, d)] == x, "projector partition")
        for v, k in ((a, 4), (b, 2), (d, 0)):
            require(all(l+2*u+r == k*u for l, u, r in zip(shift(v, 6), v, shift(v, 2))),
                    "squared temporal transfer")
    for local, gain, slope in ((F(3, 10), 50000, 72000), (F(344, 1000), 48300, 74000)):
        require(gain < slope*(1-local-F(4, 100)*F(8, 100)), "clock power comparison")
    print("Eight-slot temporal split and two rigidity bounds PASS")


def split_modes():
    for i, j in product(range(-12, 13), repeat=2):
        c, h = F(i, 8), F(j, 8)
        schur = 2*abs(c) < 1+c*c-h and c*c-h < 1
        disk = abs(c) < 1 and c*c-1 < h < (1-abs(c))**2
        require(schur == disk, "strict disk test")
        if h < 0:
            require(disk == (c*c-h < 1), "conjugate pair")
        else:
            require(disk == (abs(c) < 1 and h < (1-abs(c))**2), "real pair")
        require((abs(c+h) < 1 and abs(c-h) < 1) == (abs(c)+abs(h) < 1),
                "both exchange partners")
    print("Strict Schur and exchange partners PASS")


def exterior():
    """Direct half-line walk and independently solved reflection series."""
    n = 34
    a, b = F(3, 5), F(4, 5)
    kernel = [F(0), b]
    for t in range(2, n):
        kernel.append(kernel[t-2]-b*sum(kernel[i]*kernel[t-1-i] for i in range(t)))
    p = [F((i*i+3*i) % 13-5, 23) for i in range(n)]
    x = [F(0)]*(n+2)
    y = x.copy()
    stored = F(0)
    for t in range(n):
        require(y[1] == sum(kernel[i]*p[t-i] for i in range(t+1)), "causal reflection")
        stored += p[t]**2-y[1]**2
        x[0] = p[t]
        x, y = ([F(0)]+[c*l+d*r for l, r in zip(x[:-2], y[2:])]+[F(0)]
                for c, d in ((a, -b), (b, a)))
        require(sum(w*w for w in x+y) == stored, "exterior storage")
    print("Half-line reflection kernel and stored power PASS")


def phase_offsets():
    """Solve the rank-two fallback with one coin and three incident pairs."""
    a, b = F(3, 5), F(4, 5)
    d, e = a*a-b*b, 2*a*b
    pairs = [(F(i, 19), F(j, 19)) for i, j in ((2, 3), (-5, 1), (4, -7))]
    u = pairs[0][0]**2
    v = (a*pairs[0][0]-b*pairs[0][1])**2
    rows = []
    for X, Y in pairs:
        x, y = X**2-u, Y**2+u
        c = (a*X-b*Y)**2-v-a*a*x-b*b*y
        rows.append((e*e*(x-y)-2*d*c, 2*c, e*e*x*y-c*c))
        require(-(v-d*u+c)/e == X*Y, "signed product")
        require((a*X+b*Y)**2-(a*X-b*Y)**2 == -2*(v-d*u+c), "flip")
    l, m, p = (x-y for x, y in zip(rows[1], rows[0]))
    r, s, q = (x-y for x, y in zip(rows[2], rows[0]))
    det = l*s-m*r
    require(det and ((p*s-q*m)/det, (q*l-p*r)/det) == (u, v), "offsets")
    print("Constant-coin readout and phase flip PASS")


def matched_ports():
    """A finite two-detector ambiguity with equal budgets on a single parity."""
    def launch(x, y):
        z = {0: (F(1, 100000), 0), -2: (F(23, 900000), 0),
             -4: (x, 0), -8: (y, 0)}
        budget = F(852913, 16402500000000)
        movie = []
        for n in range(8):
            require(sum(a*a+b*b for a, b in z.values()) == budget, "paired budget")
            movie.append([sum(t*t for t in z.get(i, (0, 0))) for i in (1, 2, 3)])
            if n == 4:
                require(z[2][1] == 0, "silent returning rail")
            out = {}
            for i in range(min(z)-1, max(z)+2):
                l = z.get(i-1, (0, 0))[0]
                r = z.get(i+1, (0, 0))[1]
                out[i] = (F(3*l-4*r, 5), F(4*l+3*r, 5))
            z = out
        return movie

    x, y = F(587, 2700000), F(511, 8100000)
    a, b = launch(x, y), launch(y, x)
    require(a[:7] == b[:7], "premature detection")
    require([u-v for u, v in zip(a[7], b[7])] ==
            [F(i, 3814697265625) for i in (19594, 0, 81)], "late discrepancy")
    print("Balanced two-port ambiguity through frame six PASS")


def probe_front():
    """Whole leading power before the first return from the field seam."""
    a, b = F(3, 5), F(4, 5)
    for delay, sign in product(range(4), (-1, 1)):
        j = 22+4*delay
        z = {-j: (F(3, 5), 0), j: (0, sign*F(4, 5))}
        for n in range(1, 4+4*delay):
            out = {}
            for i in range(-j-n, j+n+1):
                x, y = z.get(i-1, (0, 0))[0], z.get(i+1, (0, 0))[1]
                out[i] = (a*x-b*y, b*x+a*y)
            z = out
            require(all(not any(v) for i, v in z.items() if abs(i) < j-n), "early front")
            for i, p in ((n-j, a*a), (j-n, b*b)):
                require(sum(t*t for t in z[i]) == p*a**(2*n-2), "whole front power")
        require(j-n == 19 and 2*n-2 == 4+8*delay, "seam exponent")
    print("Delayed seam whole-power exponents PASS")


def remote_words():
    """Exact shifted polynomial masks on a finite geometric wing."""
    m = F(1, 3)
    for d in (0, 1, 4):
        f = [F(1), F(-2), F(0), F(3)]
        for _ in range(d+1):
            f = [u-m*v for u, v in zip([0]+f, f+[0])]
        for offset in (-7, 0, 6):
            for q in range(d+1):
                require(sum((offset-2*i)**q*t*m**i for i, t in enumerate(f)) == 0,
                        "weighted moment")
        # Whole-vector lag contrasts, including overlap of changed inputs.
        def sample(j, side):
            i = j//2
            if j % 2:
                return (m**i, -2*m**i)
            e = side*f[i] if 0 <= i < len(f) else 0
            return (2*m**i-e, m**i+2*e)

        rows = []
        for side in (-1, 1):
            z = {j: sample(j, side) for j in range(-5, 2*len(f)+5)}
            rows.append([sum(j**q*v[a]*z[j+l][b] for j, v in z.items() if j+l in z)
                         for l, q, a, b in product(range(-5, 6), range(d+1), range(2), range(2))])
        require(rows[0] == rows[1], "matched spatial correlations")
    print("Remote mask polynomial and paired moments PASS")


def launch_geometry():
    def walk(z):
        return [(F(3*x-4*y, 5), F(4*x+3*y, 5)) for i in range(len(z))
                for x, y in [(z[i-1][0], z[(i+1) % len(z)][1])]]

    z = [(i-5, i*i % 7-3) for i in range(13)]
    w = walk(walk(walk(walk(z))))
    before = sum((a+b)**2 for l, r in zip(z, w) for a, b in zip(l, r))
    after = sum((64*v[i]-18*v[i-2]-18*v[(i+2) % len(z)])**2
                for v in zip(*z) for i in range(len(z)))
    require(before*2500 == after, "four-walk displacement")
    for p, s in product((0, F(1, 2), 1), (0, F(1, 4))):
        def ratio(r):
            return (s+16*r*r*p)/(F(16, 11)+s+32*(F(1199, 1000)*r)**2)
        end = max(ratio(F(1, 10)), ratio(F(3, 20)))
        require(all(ratio(F(i, 1000)) <= end for i in range(100, 151)), "field cap")
    print("Launch displacement and receiver envelopes PASS")


def anti_return():
    def sq(x):
        return sum(a*a for a in x)

    def diff(x, y):
        return tuple(a-b for a, b in zip(x, y))

    for h in (F(0), F(1, 8), F(33, 100)):
        a = (3*(1-h*h)+8*h)/(5*(1+h*h))
        c = (4*(1-h*h)-6*h)/(5*(1+h*h))
        require(a*a+c*c == 1 and c > F(7, 25), "active coin")
        x, left = F(7, 19), F(2, 17)
        y = c*x
        require(sq((a*left-c*y, c*left+a*y))-left**2 == c*c*x*x, "return")
        require(c*x+a*(-c*x/a) == 0, "return cancellation")
    for seq in product(((3, 4), (-4, 3), (5, 0)), repeat=4):
        z = seq+tuple((-x, -y) for x, y in seq)
        e = [F(sq(diff(z[(i+1) % 8], z[i-1])), 4) for i in range(8)]
        require(sum(e) == 100 and all(e[i]+e[(i+2) % 8] == 25 for i in range(8)),
                "anti-return effort")
    print("Active first return and constant-stock effort PASS")


def mirror_bonds():
    """Independent rational coefficients after stripping the common root factors."""
    f = F(101, 2621440000)
    for gap in (5, 7, 11, 21):
        for xi in (-1, 1):
            def corr(t):
                x, y = 2+t, 1-2*t
                z = {-1: (4, -3), 1: (9, 12), 0: (5*x, 5*y)}
                z.update({gap-j: (-s*v, s*u) for j, (u, v) in z.items()
                          for s in [xi if j else -xi]})
                return [sum(u*r+v*s for j, (u, v) in z.items()
                            for r, s in [z.get(j+l, (0, 0))]) / F(25)
                        for l in range(gap+3)]

            delta = [x-y for x, y in zip(corr(f), corr(-f))]
            require(delta == [-2*xi*f*{gap-1: 12, gap+1: 2}.get(j, 0)
                              for j in range(gap+3)], "mirrored link change")
    print("Mirrored selection coefficients PASS")


def active_fiber():
    """Hold the normalized A signal zero and rotate the B input back locally."""
    c, tau = F(16, 11), F(1, 2**20)
    r, s, h = F(7, 50), F(27, 200), F(1, 10)
    def gain(v, t):
        return 10*v/(c/(1+t*t)+(F(6, 5)*v-tau)*(50+40*t/(1+t*t)))

    target = gain(s, h)
    def output(t, adjacent):
        k = 50+40*t/(1+t*t)
        v = target*(c/(1+t*t)-k*tau)/(10-F(6, 5)*target*k)
        require(F(1, 10) < v < F(3, 20), "compensated radius")
        a, b = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        x, y = a/25, b/25
        field = adjacent/(c+adjacent+32*(F(6, 5)*r-tau)**2)-tau
        require(field > 0 and gain(v, t) == target, "active compensation")
        return gain(v, t), a*x+b*y, a*y-b*x, field

    base = output(h, 2*h)
    pattern = (1, 2, -1, -2)
    for span in (None, 2, 8, 27):
        def value(i):
            return h + (F(pattern[i % 4], 1000) if span is None or abs(i) <= span else 0)
        end = 10 if span is None else span
        require(value(0) != h, "hidden input")
        for i in range(1-end, end):
            require(output(value(i), value(i-1)+value(i+1)) == base, "hidden window")
        if span is not None:
            require(output(value(end), value(end-1)+value(end+1)) != base,
                    "truncated boundary")
    print("Active periodic fiber and truncated windows PASS")


def center_repair():
    """Measure the two pulse moments from the Current density on a padded line."""
    a, b, f = F(3, 5), F(4, 5), F(101, 2621440000)
    samples = []
    for t in (-f, f):
        x, y = 2+t, 1-2*t
        z = [(0, 0)]*9
        z[4] = x, y
        n, e, p = observe(z)
        mass = moment = 0
        for j in range(1, 8):
            l, r = z[j-1], z[j+1]
            dx, dy = [a*(v-u)/2 for u, v in zip(l, r)]
            tx, ty = -dx-b*r[1], dy+b*l[0]
            h = (tx**2+ty**2+dx**2+dy**2+b*b*sum(s*s for s in z[j]))/2
            mass += h
            moment += (j-4)*h
        require(mass == e, "moment density")
        samples.append(((n, e, p), moment))
    require(samples[0][0] == samples[1][0], "incident and outgoing invariants")
    require(samples[1][1]-samples[0][1] == 8*f, "reader moment jump")
    print("Paired equal charges and affine obstruction PASS")


def compact_words():
    """Compact matched correlations up to the first field read. No wrap."""
    a, b, c, tau = F(3, 5), F(4, 5), F(16, 11), F(1, 2**20)
    zero = (F(0), F(0))

    def step(z, reverse=False):
        if reverse:
            l = {j: (a*x+b*y, -b*x+a*y) for j, (x, y) in z.items()}
            return {j: (l.get(j+1, zero)[0], l.get(j-1, zero)[1])
                    for j in range(min(z)-1, max(z)+2)}
        out = {}
        for j in range(min(z)-1, max(z)+2):
            x, y = z.get(j-1, zero)[0], z.get(j+1, zero)[1]
            out[j] = (a*x-b*y, b*x+a*y)
        return out

    def power(pair):
        return sum(t*t for t in pair)

    def launch(q, centers):
        word = [s*t for s in q for t in (1, 1, -1)]
        z = {}
        for i, sign in enumerate(word):
            u = sign*F(11, 5000)
            z[2*i] = (a*u, b*u)
            z[2*i+1] = (F(13, 20)*u, F(0))
        x = step(z, True)
        movie = [x]
        require(all(t == z.get(j, zero) for j, t in step(x).items()), "undo walk")
        r, s = F(14, 100), F(135, 1000)
        for t in range(7):
            require(F(1, 10) <= min(r, s) <= max(r, s) <= F(3, 20), "radii")
            u, v = F(6, 5)*r-tau, F(6, 5)*s-tau
            if t % 2 == 0:
                h = {j: max(0, 16*r*r*power(w)/(c+32*u*u)-tau)
                     for j, w in x.items()}
                if t < 6:
                    require(not any(h.values()), "premature field")
                x = step(x)
            movie.append(x)
            r, s = 10*s/(c+50*v), 40*r*r/(c+152*u*u)
        require({j for j in h if h[j]} == set(centers), "field positions")
        heights = {h[j] for j in centers}
        require(len(heights) == 1, "field height split")
        f = heights.pop()
        y = dict(x)
        for j in centers:
            u, v = x[j]
            y[j] = (((1-f*f)*u+2*f*v)/(1+f*f), ((1-f*f)*v-2*f*u)/(1+f*f))
        # A10 power equals B9 power regardless of later local rotations.
        base, read = step(x), step(y)
        delta = {j: power(w)-power(base[j]) for j, w in read.items()}
        require({j for j in delta if delta[j]} == {j+d for j in centers for d in (-1, 1)},
                "read footprint")
        for j in centers:
            require(delta[j+1] == -delta[j-1] and delta[j+1] > F(9, 10**14),
                    "read margin")
        # Direct aperiodic cross-products for every pair of times and rails.
        scale = 5000*20*5**5
        traces = []
        for frame in movie:
            for rail in (0, 1):
                row = {j: w[rail]*scale for j, w in frame.items() if w[rail]}
                require(all(a.denominator == 1 for a in row.values()), "trace scale")
                traces.append({j: int(a) for j, a in row.items()})
        def cross(left, right):
            result = {}
            for i, u in left.items():
                for j, v in right.items():
                    result[j-i] = result.get(j-i, 0)+u*v
            return {i: v for i, v in result.items() if v}
        return f, [cross(l, r) for l in traces for r in traces]

    q = (1, 1, 1, -1)
    require(launch(q, (6, 12, 16)) == launch(q[::-1], (4, 12, 18)), "matched words")
    print("Compact equal correlations and distinct field registration PASS")


def link_contrast():
    forward, backward = {}, {}
    for x, y, u, v in product((-1, 0, 2), repeat=4):
        de = dp = 0
        for a, b in product((-1, 1), repeat=2):
            z = [(0, 0)]*9
            z[3], z[5] = (a*x, a*y), (b*u, b*v)
            _, e, p = observe(z)
            de += a*b*e
            dp += a*b*p
        require(de == -F(36, 50)*(x*u+y*v), "energy contrast")
        require(dp == F(12, 50)*(-3*x*u-8*x*v+3*y*v), "ordered momentum link")
        dot, link = -de*F(50, 36), dp*F(50, 12)
        low, high = link-3*dot, link+3*dot
        require((low, high) == (-2*x*(3*u+4*v), 2*(-4*x+3*y)*v), "link factors")
        if low and high:
            require(forward.setdefault((x, y, dot, link), (u, v)) == (u, v),
                    "right endpoint ambiguity")
            require(backward.setdefault((u, v, dot, link), (x, y)) == (x, y),
                    "left endpoint ambiguity")
    require(forward and backward, "empty link tests")
    print("Current two-pair signed link contrasts PASS")


def packet_limits():
    """Equal power witnesses. Padding prevents wrap at both exposed edges."""
    for m in (1, 2, 3, 8, 31, 128):
        for alt, (x, y, direction), sign in product(
                (False, True), ((2, 1, 1), (1, -2, -1)), (-1, 1)):
            z = [(0, 0)]*(2*m+6)
            for i in range(m):
                c = F(sign*(-1 if alt and i % 2 else 1), 10**6)
                z[3+2*i] = (x*c, y*c)
            n, e, p = observe(z)
            g = F(9, 50*m)*(2*m-1 if alt else 1)
            require(n == F(5*m, 10**12), "common packet power")
            require(e/n == F(16, 25)+g, "packet energy")
            require(p/n == direction*F(5, 3)*g, "packet current")
    print("Equal-power finite packet endpoint formulas PASS")


def wings():
    """Each exterior alone detects a full three-site, six-coordinate window."""
    columns = []
    for origin, rail in product(range(-1, 2), range(2)):
        z = {origin: (1-rail, rail)}
        for _ in range(12):
            new = {}
            for i in range(min(z)-1, max(z)+2):
                x, y = z.get(i-1, (0, 0))[0], z.get(i+1, (0, 0))[1]
                new[i] = (F(3*x-4*y, 5), F(4*x+3*y, 5))
            z = new
        columns.append(z)
    for sign in (-1, 1):
        pivots = {}
        for i, rail in product(range(4, 14), range(2)):
            row = [z.get(sign*i, (0, 0))[rail] for z in columns]
            for j, basis in sorted(pivots.items()):
                row = [a-row[j]*b for a, b in zip(row, basis)]
            if any(row):
                j = next(j for j, x in enumerate(row) if x)
                pivots[j] = [F(x, row[j]) for x in row]
        require(len(pivots) == 6, "wing rank")
    print("Free exterior windows independently rank six PASS")


def centroid_bounds():
    """Exercise lagged impulse weights and sharp radius loss at three cuts."""
    v, corrected = F(2, 9), F(-3, 7)
    turns = [(F(i-3, 20), F((-1)**i, 13+i)) for i in range(8)]
    for n, (kick, offset) in enumerate(turns, 1):
        corrected += v + offset
        v += kick
        predicted = F(-3, 7) + n*F(2, 9) + sum(
            j + (n-1-i)*a for i, (a, j) in enumerate(turns[:n]))
        require(predicted == corrected, "impulse lag")

    # Each input transports its entire mass by two sites. Check every mask.
    sites = (-5, -1, 2, 7)
    centers = []
    for t, shift in [(1, 2), (46, -2), (80, 2)]:
        src = {i+t-shift: F(j+1, 10) for j, i in enumerate(sites)}
        dst = {i+shift: a for i, a in src.items()}
        for mask in range(1 << len(src)):
            kept = {i: a for j, (i, a) in enumerate(src.items()) if mask >> j & 1}
            moved = {i+shift: a for i, a in kept.items()}
            require(sum(moved.values()) == sum(kept.values()), "cut total")
            for i in dst:
                if all(abs(i-j) > 2 or j in kept for j in src):
                    require(moved.get(i, 0) == dst[i], "locality")
        for cut in range(min(src)-3, max(src)+4):
            require(sum(a for i, a in dst.items() if i >= cut) <=
                    sum(a for i, a in src.items() if i >= cut-2), "right tail")
        centers.append([sum(i*a for i, a in d.items()) for d in (src, dst)])
    raw, local = [y-(34*x+45*z)/79 for x, y, z in zip(*centers)]
    require(raw == 4 and local == 0, "sharp local chord")
    print("Impulse history and sharp centroid bounds PASS")


if __name__ == "__main__":
    sample()
    coverage()
    wedge()
    tail()
    bath()
    scatter_window()
    transfer_port()
    eight_slots()
    split_modes()
    exterior()
    phase_offsets()
    matched_ports()
    centroid_bounds()
    wings()
    packet_limits()
    link_contrast()
    compact_words()
    center_repair()
    mirror_bonds()
    active_fiber()
    anti_return()
    launch_geometry()
    remote_words()
    probe_front()
