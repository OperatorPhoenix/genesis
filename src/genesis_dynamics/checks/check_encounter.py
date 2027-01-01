"""Outward integer intervals for the first eight ticks of the E14 encounter.

Uses the compiled stencil indices, with no trajectory or floating point
step as input. An interval receipt is separate from the Lean proofs.
"""
from genesis_dynamics.lab import search
from genesis_dynamics.lab.runtime import require


UNIT = 10**28
ZERO = (0, 0)
X = 28
N = 65


def stencil(gain):
    _, st = search.medium((2, 2, 8, 0, gain, 2), N)
    rows = [[] for _ in range(st.n)]
    for i, target in enumerate(st.edge_tgt):
        idx = [int(st.j0[i])]
        if st.m1[i]:
            idx.append(int(st.j1[i]))
        if st.m2[i]:
            idx.append(int(st.j2[i]))
        m, s = int(st.m_f64[i]), int(st.sm_f64[i])
        require(m == st.m_f64[i] and s == st.sm_f64[i], "integer multipliers")
        rows[target].append((tuple(idx), m, s))
    return rows


def tick(z, rows):
    result = []
    for row in rows:
        lo = hi = a = b = 0
        for idx, m, s in row:
            l, h = z[idx[0]]
            for j in idx[1:]:
                x, y = z[j]
                corners = l*x, l*y, h*x, h*y
                l, h = min(corners), max(corners)
            if l == h == 0:
                continue
            scale = UNIT**(3-len(idx))
            l, h = l*scale, h*scale
            lo += min(s*l, s*h)
            hi += max(s*l, s*h)
            a += m*max(0, l, -h)
            b += m*max(abs(l), abs(h))
        # Denominators are strictly positive. Apply the monotone deadzone
        # after taking the extreme ratios. UNIT is divisible by 2**20.
        d = 16*UNIT**3
        lower = 11*lo*UNIT // (d+11*(b if lo >= 0 else a))
        upper = -((-11*hi*UNIT) // (d+11*(a if hi >= 0 else b)))
        tau = UNIT // 2**20
        result.append(tuple(max(v-tau, 0)+min(v+tau, 0) for v in (lower, upper)))
    return result


def put(z, x, mask, lo, hi):
    for i in range(8):
        z[7*(X+x+i//4)+i%4] = (-hi, -lo) if mask & (1 << i) else (lo, hi)


def check(z, x, mask):
    for i in range(8):
        l, h = z[7*(X+x+i//4)+i%4]
        require((-h if mask & (1 << i) else l) > 0, "outgoing sign")


def isolate(z, x, clear):
    return [v if (j%7 >= 4 and not clear) or j//7-X in (x, x+1)
            else ZERO for j, v in enumerate(z)]


def exact_merge():
    from fractions import Fraction
    from genesis_dynamics.lab.kernel import law
    csr, _ = search.medium((2, 2, 8, 0, 1, 2), 49)
    traces = []
    for l, r in ((3, 175), (89, 108)):
        state = [Fraction(0)] * (49*7)
        for x, m in ((20, l), (25, r)):
            for i in range(8):
                state[7*(x+i//4)+i%4] = Fraction(-7 if m & (1 << i) else 7, 8)
        frames = [tuple(state)]
        for _ in range(3):
            frames.append(tuple(law.step_exact_fraction(csr, frames[-1])))
        require(all(len(row) == 343 and all(isinstance(v, Fraction) for v in row)
                    for row in frames), "exact trajectory")
        traces.append(frames)
    require([a == b for a, b in zip(*traces)] == [False, False, False, True], "merger")
    print("Exact equal-launch merger PASS for 343 coordinates")


def exchange():
    # Gain zero decouples the field. Compare only the four matter channels.
    rows = stencil(0)
    def first(s):
        z = [ZERO] * (7*N)
        a = 883546509921256*UNIT//10**15
        b = 883546509921258*UNIT//10**15
        put(z, 0, s, a, b)
        for x, m in ((-1, 6), (2, 15), (4, 14), (5, 14), (6, 0)):
            for i in range(4):
                z[7*(X+x)+i] = (-b, -a) if m & (1 << i) else (a, b)
        return tick(z, rows)

    for s, q, l, r in ((7, 7, 185, 141), (153, 153, 86, 160), (112, 112, 56, 56),
                       (7, 153, 185, 160), (153, 7, 86, 141)):
        z = first(s)
        x = 7*(X+3)
        z[x:x+4] = first(q)[x:x+4]
        for keep, targets in ((None, {-1: l, 4: r}), (0, {-1: l}), (3, {4: r})):
            u = z if keep is None else isolate(z, keep, True)
            for _ in range(5):
                u = tick(u, rows)
            for x, mask in targets.items():
                check(u, x, mask)
            for j, (lo, hi) in enumerate(u):
                if j%7 >= 4:
                    continue
                if any(j//7-X in (p, p+1) for p in targets):
                    require(max(lo, -hi)*100 >= 49*UNIT, "output floor")
                else:
                    require(lo == hi == 0, "debris")
    print("Five exchanges and ten independent regenerations PASS")


def run(gain):
    rows = stencil(gain)
    z = [ZERO]*(7*N)
    # Includes both the rounded launch and the high root. The scalar
    # residual changes sign between these two rational endpoints.
    l = 883546509921256*UNIT//10**15
    h = 883546509921258*UNIT//10**15
    def residual(v):
        return 176*v**3*UNIT-(v+UNIT//2**20)*(16*UNIT**3+176*v**3)
    require(residual(l) > 0 > residual(h), "root bracket")
    put(z, 0, 89, l, h)
    r = 56*UNIT//100
    put(z, 5, 108, r-UNIT//10**15, r+UNIT//10**15)
    left, right = isolate(z, 0, True), isolate(z, 5, True)
    for t in range(1, 9):
        z = tick(z, rows)
        if t <= 3:
            left, right = tick(left, rows), tick(right, rows)
            if t < 3:
                require(all(a == ZERO or b == ZERO for a, b in zip(left, right)), "overlap")
                require(z == [b if a == ZERO else a for a, b in zip(left, right)], "early coupling")
            else:
                require(any(u > b+d or v < a+c for (u, v), (a, b), (c, d)
                            in zip(z, left, right)), "absent contact")
        if t == 4:
            for x, dest, mask in ((0, -4, 27), (3, 7, 177)):
                for clear in (False, True):
                    cut = isolate(z, x, clear)
                    for _ in range(4):
                        cut = tick(cut, rows)
                    check(cut, dest, mask)
    check(z, -4, 27)
    check(z, 7, 177)
    print("E14 gain", gain, "PASS through tick eight, widest interval",
          max(b-a for a, b in z)/UNIT)


def verify_balance():
    """Check the trial 44176 survivor system with exact elimination."""
    from fractions import Fraction
    from pathlib import Path
    import re

    def rank(rows):
        basis = {}
        for row in rows:
            v = list(map(Fraction, row))
            for i in sorted(basis):
                v = [a - v[i]*b for a, b in zip(v, basis[i])]
            if any(v):
                pivot = next(i for i, x in enumerate(v) if x)
                basis[pivot] = [x/v[pivot] for x in v]
        return len(basis)

    path = (Path(__file__).resolve().parents[1] / "_lean/SurvivorLaws.lean")
    text = path.read_text(encoding="utf8")
    pattern = r"w (\d+) \+ w (\d+) = w (\d+) \+ w (\d+)"
    rows = [list(map(int, r)) for r in re.findall(pattern, text)]
    mirror = [6, 8, 9, 7, 10, 11, 0, 3, 1, 2, 4, 5]
    require(len(rows) == 20 and rows[10:] == [[mirror[i] for i in r] for r in rows[:10]],
            "survivor reflections")
    matrix = [[r[:2].count(i)-r[2:].count(i) for i in range(12)] for r in rows]
    odd = [[i, mirror[i]] for i in range(12)]
    require(rank(matrix) == 11 and rank(matrix + [[r.count(i) for i in range(12)]
                                                 for r in odd]) == 12, "survivor rank")
    print("Trial 44176 survivor rank 11, with odd symmetry 12")


def verify_medium():
    """Exact endpoint checks for the reduced medium after the final load."""
    from fractions import Fraction as Q

    c, tau, eps = Q(16, 11), Q(1, 2**20), Q(1, 10**8)
    lower, upper = Q(7, 11) - 151*eps, Q(7, 11) - 149*eps

    def residual(x):
        return 4*x/(c+4*x) - tau - x

    require(residual(lower) > 0 > residual(upper), "vacuum bracket")
    z = lower-eps
    k = 4*c/(c+4*z)**2
    guard = (7-11*z)/(c+7+11*z+8*z*z)
    require(upper+eps < Q(7, 11) and guard < tau and k < Q(3639, 10000),
            "medium estimate")
    # Positive control outside the tube. The zero support state is
    # absorbing for the support row, while its mismatch can be active.
    require(7/(c+7) > tau, "missing dark-support contrast")
    print("Regenerative support vacuum, mismatch and contraction PASS")


if __name__ == "__main__":
    verify_medium()
    verify_balance()
    exact_merge()
    exchange()
    run(1)
    run(0)
