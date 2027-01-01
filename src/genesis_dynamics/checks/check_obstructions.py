"""Independent checks for GeodesicBellLaws, GeodesicSymmetryLaws and GeodesicChainLaws."""
from fractions import Fraction as Q
from itertools import product
from math import cos, factorial, log2, pi

from genesis_dynamics.lab.kernel import law
from genesis_dynamics.lab.runtime import require


def bell():
    # All extreme signed assignments at two weight levels per setting.
    # Slot order 00, 01, 10, 11.
    count = 0
    for a in product((-1, 1), repeat=4):
        for b in product((-1, 1), repeat=4):
            d = abs(a[1]-a[0])+abs(a[3]-a[2])+abs(b[2]-b[0])+abs(b[3]-b[1])
            for w in product((1, 3), repeat=4):
                s = sum(x*y*z*t for x, y, z, t in zip(a, b, w, (1, 1, 1, -1)))
                require(abs(s) <= sum(w)-min(w)*(2-min(d, 2)), "Bell budget")
                count += 1
    # Local deterministic outcomes. Each history loses one setting pair.
    # Each pair selects uniformly among the other three. Mix with the
    # common uniform law to attain every intermediate budget.
    local = set()
    for a, b, c, d in product((-1, 1), repeat=4):
        local.add((a*c, a*d, b*c, -b*d))
    losing = [tuple(1-2*(i == j) for j in range(4)) for i in range(4)]
    require(set(losing) <= local, "local strategies")
    for q in (Q(0), Q(1, 3), Q(1)):
        w = [[(1-q)/4+q*(i != j)/3 for j in range(4)] for i in range(4)]
        require(all(sum(row) == 1 for row in w), "normalized samples")
        s = sum(w[i][j]*losing[i][j] for i, j in product(range(4), repeat=2))
        require(s == 2+2*q and sum(map(min, w)) == 1-q, "sharp overlap")
        # The other extreme uses identical sampling but mixes local
        # histories with remote flips. Average over the fair shared sign.
        scores = []
        for change in (False, True):
            pairs = [[(r, -r if change and i == 3 else r) for r in (-1, 1)]
                     for i in range(4)]
            require(all(sorted(b for _, b in pair) == [-1, 1] for pair in pairs),
                    "marginal equality")
            scores.append(sum(sign*Q(sum(a*b for a, b in pair), 2)
                              for sign, pair in zip((1, 1, 1, -1), pairs)))
        require((1-q)*scores[0]+q*scores[1] == 2+2*q, "sharp remote bound")
    print("Bell budgets PASS", count)


def physical():
    def complete(n):
        return law.compile_incoming_to_csr(
            n, [[(1, 1, (j,)) for j in range(n) if j != i] for i in range(n)])

    csr = complete(65)
    law.ConstraintAuditor.audit(csr, strict=True)
    for perm in ([1, 0, *range(2, 65)], [*range(1, 65), 0]):
        require(law.check_hypergraph_automorphism(csr, perm)[0], "symmetry generator")
    require(law.step_exact_fraction(csr, [0, 1]+[0]*63)[0] > 0, "65-site influence")
    require(factorial(65)//2 > factorial(64), "simple quotient order")
    try:
        law.ConstraintAuditor.audit(complete(66), strict=True)
    except law.GeodesicConstraintError as e:
        require("DEG-IN-CAP" in str(e) and "65" in str(e), str(e))
    else:
        raise ValueError("65 inputs accepted")
    # A denominator-only shortcut opens an otherwise excluded dependency.
    for shortcut in (False, True):
        row = [(1, 8, (0,))] + ([(0, 8, (2,))] if shortcut else [])
        net = law.compile_incoming_to_csr(3, [row, [(1, 1, (0,))], [(1, 8, (2,))]])
        law.ConstraintAuditor.audit(net, strict=True)
        left, right = [1, 0, 0], [1, 0, 1]
        for _ in range(3):
            left, right = (law.step_exact_fraction(net, z) for z in (left, right))
            require((left[0] != right[0]) == shortcut, "shunt dependency")
    print("65-site boundary and silent shunt control PASS")


def chain():
    # A joint edge described by four counts. Enumerate all pairs,
    # reversing the meaning of the last endpoint before this calculation.
    edges = [(Q(a+b, 4), Q(a+c, 4), Q(b+c, 4))
             for a, b, c in product(range(5), repeat=3) if a+b+c <= 4]
    for (p, q, e), (r, s, f) in product(edges, repeat=2):
        require(abs(2*p-1) <= e+abs(q-r)+f+abs(s-(1-p)), "loop")
    # A shared prior sign. Each oriented edge has matching deterministic
    # endpoints. The final wrap has conditional TV one but pooled TV zero.
    wrap = [2*p-1 for p in (0, 1)]
    require(sum(wrap) == 0 and sum(map(abs, wrap)) == 2, "hidden wrap")

    def info(x):
        return -x*log2(x) if x else 0

    for j in range(257):
        p = j/256
        h = info(p)+info(1-p)
        require(h+1e-14 >= 1-abs(2*p-1), "entropy tent")
        for w in (0, .25, .75, 1):
            require(abs(info(w*p)+info(w*(1-p))-info(w)-w*h) < 1e-14, "split")
    # The same hidden bit reused forever. The one-round marginal is
    # fair every time. Only the first split contributes transcript entropy.
    prior = {(): Q(1)}
    for t in range(10):
        histories = {(r,)*(t+1): Q(1, 2) for r in (0, 1)}
        for prefix, mass in prior.items():
            require(sum(w for word, w in histories.items() if word[:-1] == prefix) == mass,
                    "history ledger")
        gain = sum(map(info, histories.values()))-sum(map(info, prior.values()))
        require(gain == int(t == 0), "reused bit")
        prior = histories
    print("Chain PASS", len(edges)**2, "pairs. Ideal bit floors",
          {n: 1-n*(1-cos(pi/n))/2 for n in (4, 8, 64)})


if __name__ == "__main__":
    bell()
    physical()
    chain()

