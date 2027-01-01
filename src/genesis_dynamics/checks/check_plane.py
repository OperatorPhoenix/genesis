"""Independent sparse-line verification of the prepared 2D wake.
One generation applies the horizontal rule and then the vertical rule.
No torus, material labels or runtime steering.
"""
from collections import defaultdict
from itertools import product

from genesis_dynamics.lab.encounter_studies import fabric
from genesis_dynamics.lab.runtime import require


def rect(xs, ys):
    return set(product(xs, ys))


def axis(z, vertical):
    rows = defaultdict(set)
    for x, y in z:
        if vertical:
            x, y = y, x
        rows[y].add(x)
    return {(y, x) if vertical else (x, y)
            for y, row in rows.items() for x in fabric.step(row)}


def tick(z):
    return axis(axis(z, False), True)


def trace(z, n=70):
    result = [z]
    for _ in range(n):
        result.append(tick(result[-1]))
    return result


def fly(x):
    return (x, x+2)


def probes(t):
    return rect((-8, -5, 8, 11), fly(-44+2*t))


def test(t):
    return rect((-34, -31), fly(147-2*t))


def out(t):
    return rect(fly(-32+2*(t-60)), fly(27-2*(t-60)))


def wake(m):
    tip = rect((-1-2*m, 1-2*m), fly(2*m-2))
    neck = rect((3-2*m,), fly(2*m-6))
    trail = {(x, y) for k in range(m-2) for x in (-1-2*k,) for y in fly(2*k)}
    return tip | neck | trail


left = rect((-20, -8, 11), (0, 3))
right = rect((-8, 11, 23), (0, 3))
core = rect((-4, 0, 3), (0, 3))


def run():
    # Compare the scaled-coordinate formula in GeodesicPlaneLaws with
    # the physical-coordinate description, including the growing end.
    for m in range(5, 80):
        support = {(-1-2*i, 2*j) for i in range(m+1) for j in range(m+1)
                   if (i <= m-3 and i <= j <= i+1)
                   or (i == m-2 and m-3 <= j <= m-2)
                   or (i >= m-1 and j >= m-1)}
        require(support == wake(m) and tick(support) == wake(m+1), "isolated growth")
    A, B, U, V = [trace(s | probes(0) | p) for s in (left, right) for p in (test(0), set())]
    require(A[9] == core | probes(9) | test(9), "formation")
    require(next(t for t in range(71) if A[t] ^ B[t] != test(t)) == 58, "first departure")
    for t in range(71):
        require(U[t] ^ V[t] == test(t), "reflected preparation")
        if t >= 28:
            require(B[t] == core | probes(t) | wake(t-23), "wake")
        if t >= 60:
            require(out(t) <= A[t] - B[t] and tick(out(t)) == out(t+1), "outgoing")
    for s, p in ((set(), probes(0)), (left, set()), (right, set()),
                 (rect((-8, 11), (0, 3)), probes(0))):
        base = trace(s | p)
        changed = trace(s | p | test(0))
        require(all(changed[t] ^ base[t] == test(t) for t in range(71)), "control")
    cut, base = trace(A[50]-core, 16), trace(B[50]-core, 16)
    reset = trace(core | probes(50) | test(50), 16)
    for j in range(1, 17):
        t = j+50
        require(cut[j] ^ base[j] == A[t] ^ B[t], "source removal")
        require(reset[j] == core | probes(t) | test(t), "wake removal")
    return A, B, U, V



def roles(A, B):
    """Classify the last ten transitions only. Check unbounded guides in Lean."""
    reference = trace(B[70], 42)
    result = {}
    for site in (A[70] ^ B[70]) - out(70):
        tail = [z ^ ref for z, ref in zip(trace(B[70] ^ {site}, 42), reference)][-11:]
        role = "erased" if not tail[-1] else "other"
        if all(tail):
            dx, dy = (x-y for x, y in zip(min(tail[-1]), min(tail[-2])))
            steps = list(zip(tail, tail[1:]))
            if all({(x+dx, y+dy) for x, y in v} == w for v, w in steps):
                role = "vacuum" if all(tick(v) == w for v, w in steps) else "context"
        result[site] = (role, tail)
    return result


def debris(A, B):
    from collections import Counter
    records = roles(A, B)
    counts = Counter(k for k, _ in records.values())
    require(counts == dict(vacuum=63, context=26, erased=6, other=9), "finite census")
    shapes = Counter()
    for role, tail in records.values():
        for z in tail:
            if role in ("vacuum", "context"):
                x, y = min(z)
                if role == "vacuum":
                    require(z == rect(fly(x), fly(y)), "four-site box")
                else:
                    require(x % 2 == 1, "parity")
                    if len(z) == 1:
                        require(abs(x+y) == 3, "guide offset")
                    else:
                        p = {(x, y), (x+2, y), (x, y+2)}
                        if len(z) == 5:
                            p |= {(x+2, y+2), (x+2, y+4)}
                        require(z == p and x+y == -9, "guide shape")
        if role == "context":
            shapes[len(tail[-1])] += 1
    require(shapes == {1: 16, 3: 6, 5: 4}, "guide sizes")
    print("Debris through generation 112", dict(counts), "guided sizes", dict(shapes))

if __name__ == "__main__":
    A, B, U, V = run()
    debris(A, B)
    print("Sparse replay PASS. First departure 58. Extra difference sizes at 60 and 70",
          [len((A[t] ^ B[t]) - out(t)) for t in (60, 70)])
