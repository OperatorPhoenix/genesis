"""Independent exact derivative bounds and two-channel fabric regression.

Run with python -B -O tools/atlas_tools/_check_geodesic_fabric.py.
"""
from fractions import Fraction as Q
from itertools import product

import numpy as np

from genesis_dynamics.lab.encounter_studies import fabric
from genesis_dynamics.lab.runtime import require


def certificate(st):
    c, tau = Q(16, 11), Q(1, 2**20)
    dx, dy = Q(1, 100), Q(1, 200)
    a, b = Q("0.4434929834323935"), Q("0.4434929834323938")

    def relay(x):
        return 8*x/(c+8*x)-tau

    def residual(x):
        y = relay(x)
        return 16*y**3/(c+32*y**3)-tau-x

    require(residual(a) > 0 > residual(b), "missing amplitude bracket")
    g = 8*c/(c+8*(a-dx))**2
    lo, hi = relay(a)-dy, relay(b)+dy
    den_lo, den_hi = c+32*lo**3, c+32*hi**3
    # Extract the compiled x receiver at site 3, independent of sign analysis.
    edges = []
    for i in np.flatnonzero(st.edge_tgt == 6):
        require(st.m1[i] and st.m2[i], "expected cubic")
        js = [int(j[i]) for j in (st.j0, st.j1, st.j2)]
        require(all(x % 2 and 3 <= x <= 11 for x in js), "wrong inputs")
        m = int(st.sm_f64[i])
        require(m == st.sm_f64[i] and abs(m) == st.m_f64[i], "noninteger weight")
        edges.append((m, [(j-3)//2 for j in js]))
    require(len(edges) == 6 and sum(abs(m) for m, _ in edges) == 32, "load")
    h = Q(0)
    for q in product((-1, 1), repeat=5):
        l, u, x, v, r = q
        sign = x if l != r else l*u*v
        aligned = [(m*sign*q[i]*q[j]*q[k], (i, j, k)) for m, (i, j, k) in edges]
        require(sum(m for m, _ in aligned) == 16, "interference")
        low = (24*lo**3-8*hi**3)/den_hi
        high = (24*hi**3-8*lo**3)/den_lo
        require(tau < low < high < 1, "sign margin")
        # Partial = sum multiplicity * (signed weight - load*ratio)
        # times the remaining two factors, divided by the common denominator.
        total = Q(0)
        for j in range(5):
            left = right = Q(0)
            for m, js in aligned:
                scale = js.count(j)
                left += scale*(m-abs(m)*high)*(lo if m > 0 else hi)**2
                right += scale*(m-abs(m)*low)*(hi if m > 0 else lo)**2
            total += max(abs(left), abs(right))/den_lo
        h = max(total, h)
    require(g < Q(481, 1000) and h < Q(1847, 1000), "gradient bounds")
    require(g*dx < dy and h*dy < dx, "rectangle")
    print("Compiled sign and derivative checks PASS", float(g), float(h), float(g*h))
    return np.array([float(a), float(relay(a))])


def witness(st, ab):
    # X uses raw signs here. Vary Y independently and keep the other
    # 64 X sites outside the specified word free to vary as well.
    root = 18091043619130531113
    rng = np.random.default_rng(19424)
    for p in (0, 1):
        foil = (-7, -5, -1) if p else (-4, 3, 12)
        for changes in ((), (14,), (15,), (16,), (17,), foil):
            word = root ^ (p << 32) ^ sum(1 << (32+i) for i in changes)
            m = p ^ (changes == foil)
            e = p ^ bool(changes)
            for _ in range(2):
                z = rng.choice([-1, 1], size=(128, 2))*ab
                z[32:96, 0] = [ab[0]*(1-2*((word >> j) & 1)) for j in range(64)]

                def advance(v):
                    return st.step(st.step(v.ravel())).reshape(128, 2)

                def bits(i, n):
                    return (z[64+i:64+i+n, 0] < 0).astype(int).tolist()

                require(bits(0, 1) == [p], "initial past")
                for t in range(1, 10):
                    z = advance(z)
                    if t <= 2 and changes != foil:
                        require(bits(0, 1) == [1], "origin")
                    if t == 7:
                        require(bits(-3, 9) == [1, 0, 0, m, 1, 1, 1, e, 1], "g7 motif")
                    if t == 8:
                        require(bits(-1, 5) == [1-m, m, 1, m | e, e], "g8 OR")
                require(bits(1, 1) == [int(m == e)], "g9 comparison")
                poked = z.copy()
                poked[65, 0] *= -1
                for _ in range(3):
                    z, poked = advance(z), advance(poked)
                require(bits(0, 1) == [int(m == e)] and
                        (poked[64, 0] < 0) == (m != e), "g12 intervention")
    print("Ten histories and both false confirmations with independent Y signs PASS")


def feedback(st, ab):
    from itertools import product

    def advance(v, n):
        for _ in range(n):
            v = st.step(st.step(v.ravel())).reshape(128, 2)
        return v

    def table(v):
        out = []
        for a, b in product((0, 1), repeat=2):
            q = v.copy()
            q[[63, 67], 0] = abs(q[[63, 67], 0])*[1-2*a, 1-2*b]
            out.append(int(advance(q, 2)[64, 0] < 0))
        return out

    rng = np.random.default_rng(17205)
    for extra, z in product((0, 1), repeat=2):
        template = rng.choice([-1, 1], size=(128, 2))*ab
        early = []
        for p in (0, 1):
            k = p ^ z
            word = 17205360001980041135 ^ (p << 35) ^ (z << 12) ^ (extra << 51)
            x = template.copy()
            x[32:96, 0] = [ab[0]*(1-2*((word >> j) & 1)) for j in range(64)]
            require((x[[63, 67], 0] < 0).tolist() == [1, p], "initial ports")
            require(table(x) == [1, 1, 0, 1], "initial table")
            y = advance(x, 2)
            early.append(y[:, 0] < 0)
            require(early[-1][64] == p, "early answer")
            ten = advance(y, 8)
            bits = [1, 0, k, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 1, 0,
                    (1-extra)*(1-p), 1-extra, extra, 1, 1-extra, 1]
            require((ten[54:75, 0] < 0).tolist() == bits, "g10 cone")
            for u, v in ([(0, 0)] if extra else product((0, 1), repeat=2)):
                q = ten.copy()
                q[[56, 69], 0] *= [1-2*u, 1-2*v]
                late = advance(q, 3)
                h = k ^ u
                window = [1, h, 0, 1, extra, extra, extra, (1-extra)*(p ^ v), 1]
                require((late[60:69, 0] < 0).tolist() == window, "late window")
                expected = [1-h, h, h, 1-h] if extra else [0, 0, h, 1-h]
                require(table(late) == expected, "late table")
                require((advance(late, 2)[64, 0] < 0) == (k if extra else z ^ u ^ v),
                        "feedback answer")
        require(np.flatnonzero(early[0] ^ early[1]).tolist() == [64], "only center")
    print("Feedback windows, tables, paired interventions and +19 control PASS")


def replay():
    n = 128
    csr, st = fabric.build(n)
    ab = certificate(st)
    witness(st, ab)
    feedback(st, ab)
    coords = np.arange(-64, 64)
    base = np.where(coords % 8 < 4, 1, -1)
    rng = np.random.default_rng(44176)
    for seed, recorded in zip(fabric.starts, ({0, 3}, {-4, 0, 3}, {0, 3, 7}), strict=True):
        for hold in (0, 1, 251):
            z = base[:, None]*(ab+rng.uniform(-1, 1, (n, 2))*[.00999, .00499])
            z[np.array(sorted(seed))+64] *= -1
            oracle = fabric.law.step_exact_fraction(csr, z.ravel())
            require(abs(np.asarray(oracle, float)-st.step(z.ravel())).max() < 1e-14, "oracle")
            def compare(state, defects):
                expected = base.copy()
                for site in defects:
                    expected[site+64] *= -1
                require(np.all(np.sign(state) == expected[:, None]), "sign pattern")
                require(np.all(abs(abs(state)-ab) < [.01, .005]), "amplitudes")
            for _ in range((10 if seed == {-8, 11} else 18)+hold):
                z = st.step(z.ravel()).reshape(n, 2)
            compare(z, recorded)
            z[[64, 67]] *= -1
            for i in range(20):
                z = st.step(st.step(z.ravel())).reshape(n, 2)
                left = -4+2*i if -4 in recorded else 5-2*i
                compare(z, {left, left+2} if len(recorded) == 3 else set())
    print("Both directions and empty control PASS at three hold durations")


if __name__ == "__main__":
    replay()
