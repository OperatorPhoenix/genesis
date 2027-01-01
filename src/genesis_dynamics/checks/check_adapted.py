"""Exact margins for the GENESIS return, adapted norm and precision laws.

An optional receipt supplies rational power bounds and residual only.
The interval derivative bound must be established by the profile verifier.
"""
import json
import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path


def margins(total, terminal, error, residual, radius=F(1, 10**20), q=F(123, 125)):
    if not (0 <= q < 1 and radius > 0 and total >= 1 and min(terminal, error, residual) >= 0):
        raise ValueError("invalid envelope")
    loss = 1 - terminal - total * error
    if loss <= 0:
        raise ValueError("no certified adapted decrease")
    factor = 1 - loss / total
    spare = (1 - q) * radius - total * residual
    if factor > q or spare <= 0:
        raise ValueError("contraction or trapping margin")
    return factor, spare


def resting():
    factor, spare = margins(50, F(2, 5), F(1, 10000), F(1, 10**14),
                            F(1, 10**10), F(993, 1000))
    if factor != F(9881, 10000) or spare != F(2, 10**13):
        raise ArithmeticError("resting return")
    # Outward raw cubic terms for a pair with all other sites silent.
    for x0, x1, x2, y1, y3 in product((F(-1, 2), F(0), F(1, 3)), repeat=5):
        for v in (F(0), F(-29, 20)):
            d = x2*y3 - x1*y1 + x2*v
            s0 = 8*x0*x2*(y3+v) - 8*x0*x1*y1
            s3 = 8*x2*x2*(y3+v) - 8*x1*x2*y1
            if (s0, s3) != (8*x0*d, 8*x2*d):
                raise ArithmeticError("raw outward rows")
    print("Rest and raw pulse PASS", factor, "spare", float(spare))


def mutual():
    factor, _ = margins(40, F(2, 5), F(1, 10000), F(1, 10**14),
                        F(1, 10**9), F(986, 1000))
    if factor != F(9851, 10000):
        raise ArithmeticError("pair return")
    for cost, guard, step in ((1 + 7*5, 55, 128), (5*5 + 2*(1+5+4*5), 112, 256)):
        if F(2*cost + 1)/F(7, 5) + 1 >= guard or guard + step//2 > step:
            raise ArithmeticError("hop margin")
        if (guard + 1 + step//2) // step:
            raise ArithmeticError("missing rounded-zero counterexample")

    def clip(s, d):
        return (1 if s >= 0 else -1) * max(0, abs(s)/(F(16, 11) + d) - F(1, 2**20))

    def first(x):
        return tuple(clip(v + 7*v**3, abs(v) + 7*abs(v**3)) for v in x)

    def second(x):
        result = []
        for i, v in enumerate(x):
            terms = [5*v**3]
            for l in (x[i-1], x[(i+1) % len(x)]):
                row = [l, -l**3, 4*v*v*l]
                if sum(row) != l*(1-l*l+4*v*v) or l*sum(row) < 0:
                    raise ArithmeticError("neighbor sign")
                terms.extend(row)
            result.append(clip(sum(terms), sum(map(abs, terms))))
        return tuple(result)

    def neg(x):
        return tuple(-v for v in x)

    # A finite ring exercises the algebra only, independently of the line receipts.
    for x in product((F(-1), F(0), F(4, 5)), repeat=3):
        a, b = x, first(x)
        for _ in range(2):
            a, b = neg(second(b)), first(a)
        expected = neg(second(first(x)))
        if (a, b) != (expected, first(expected)) or second(neg(x)) != neg(second(x)):
            raise ArithmeticError("signed two-step lift")
    print("Pair lift, neighbor sign and capture margins PASS", factor)


def coast():
    # Normalized radius 1. A uniform remainder can sustain a two-cycle.
    inward = 1 - F(1, 2*40) + F(40, 4000)
    if inward != F(399, 400):
        raise ArithmeticError("coasting margin")
    state = F(1, 4000)
    for n in range(6):
        if state != F((-1)**n, 4000):
            raise ArithmeticError("nonconvergent test")
        for j in range(40):
            t = 13 + 40*n + j
            peak = state + F(j, 40) - 2*n
            if abs(peak + F(t, 20)) > 1 + F(13, 20) + 2:
                raise ArithmeticError("moving frame")
        state = -max(-F(1, 4000), min(state, F(1, 4000)))
    print("Coasting bound and two-cycle control PASS", inward)


def precision():
    # Magnitudes in units of the current grid. The error in an exact
    # cubic includes three input differences and two truncations.
    signal = 64 * 5 + 2
    ratio = F(signal + signal + 1) / F(7, 5) + 1
    if not (ratio < 462 < 600 and ratio + 512 < 1024):
        raise ArithmeticError("grid margin")
    tau = 1 << 12
    for sign, gap in product((-1, 1), range(-tau, tau + 1)):
        if abs(gap) <= 600:
            continue
        z = 0 if gap < 0 else sign * ((gap + 512) // 1024) * 1024
        for delta in (-ratio, ratio):
            x = sign * (tau + gap) + delta
            y = max(x - tau, 0) + min(x + tau, 0)
            if abs(y - z) > 1024 or (y == 0) != (z == 0):
                raise ArithmeticError("clipping or rounding")
    # Negative integer right shifts round toward minus infinity.
    d = 1 << 12
    for a, b, c in product((-d, -71, 0, 23, d), repeat=3):
        v = (a * b // d) * c // d
        for i, j, k in product((-1, 1), repeat=3):
            x, y, z = a+i, b+j, c+k
            if max(abs(x), abs(y), abs(z)) <= d and abs(F(x*y*z, d*d)-v) > 5:
                raise ArithmeticError("signed cubic")
    print("Grid margins and signed clipping PASS", ratio, ratio + 512)


def check(path=None):
    precision()
    resting()
    mutual()
    coast()
    args = (36, F(2, 5), F(1, 4000), F(1, 10**26))
    factor, spare = margins(*args)
    if factor != F(11803, 12000):
        raise ArithmeticError("unexpected factor")
    for index, value in enumerate((40, F(1), F(1, 50), F(1, 10**22))):
        try:
            margins(*args[:index], value, *args[index+1:])
        except ValueError:
            continue
        raise ArithmeticError("accepted adverse envelope")
    print("Adapted margin PASS", factor, "spare", float(spare))
    if path is not None:
        record = json.loads(Path(path).read_text(encoding="utf8"))
        powers = list(map(F, record["power"]))
        residual = F(record["residual"])
        if (len(powers) != 9 or powers[0] != 1 or min(powers) < 0 or
                sum(powers[:8]) > args[0] or powers[8] > args[1] or residual > args[3]):
            raise ValueError("receipt outside theorem envelope")
        print("Receipt powers and residual PASS",
              float(margins(sum(powers[:8]), powers[8], args[2], residual)[0]))


if __name__ == "__main__":
    check(*sys.argv[1:])
