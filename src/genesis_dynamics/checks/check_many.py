"""Directed interval checks on bare 19424. All launches occur at tick zero."""
from fractions import Fraction as Q

from .check_prediction import S, rows, advance, shrink
from genesis_dynamics.lab.runtime import require


def pair(x, mask, value=Q(".88")):
    p, q = int(value*S), -int((-value*S)//1)
    return {(x+j//4, j % 4): (-q, -p) if mask >> j & 1 else (p, q) for j in range(8)}


def launch(mask, requests):
    z = pair(0, 38) | pair(3, mask, Q(".8")) | pair(-401, 7) | pair(454, 238)
    if requests & 1:
        z.update(pair(-1004, 177))
    if requests & 2:
        z.update(pair(1107, 27))
    return z


def confirm(z, expected):
    require(expected.keys() == z.keys(), "unexpected support")
    for site, (p, _) in expected.items():
        lo, hi = z[site]
        require(lo > S//2 if p > 0 else hi < -S//2, "sign or amplitude")


def forwarding(stencil):
    # Use an enclosure of the free scalar limit, then widen by 10^-49.
    lo, hi = int(Q(".88")*S), int(Q(".89")*S)+1
    for _ in range(199):
        a = shrink(176*S*lo**3//(16*S**3+176*lo**3))
        b = shrink(-((-176*S*hi**3)//(16*S**3+176*hi**3)))
        require(lo <= a <= b <= hi, "free enclosure")
        lo, hi = a, b
    width = S//10**49 + 1
    p, q = lo-width, hi+width
    for m, expected, dx in ((177, 177, 1), (78, 78, 1), (17, 238, 0), (238, 17, 0)):
        u = {k: (-q, -p) if a < 0 else (p, q) for k, (a, _) in pair(0, m).items()}
        v = advance(u, stencil)
        confirm(v, pair(dx, expected))
        for a, b in v.values():
            require(p <= min(abs(a), abs(b)) <= max(abs(a), abs(b)) <= q, "hold")
    for mask, receiver in ((177, 17), (78, 238)):
        terminal = pair(0, mask) | pair(3, 255-receiver)
        near = S//10**11
        final = {k: (-hi-near, -lo+near) if v < 0 else (lo-near, hi+near)
                 for k, (v, _) in terminal.items()}
        for _ in range(11):
            require(any(max(l, -h) > 0 for l, h in final.values()), "terminal silence")
            final = advance(final, stencil)
        require(not final, "terminal response")
        signs = pair(0, mask) | pair(3, receiver)
        z = {k: (-q, -p) if v < 0 else (p, q) for k, (v, _) in signs.items()}
        for t in range(206):
            require(z and all(-t <= x <= 4+t for x, _ in z), "forward cone")
            z = advance(z, stencil)
        confirm(z, pair(207, 255-mask))
        for a, b in z.values():
            require(max(abs(abs(a)-hi), abs(abs(b)-lo)) < S//10**8, "forward box")
        for _ in range(194):
            z = advance(z, stencil)
        confirm(z, pair(401, 255-mask))
        for a, b in z.values():
            require(p <= min(abs(a), abs(b)) <= max(abs(a), abs(b)) <= q, "re-entry")
    print("Both forward contacts, 400-tick re-entry and terminal erasures PASS")


def check():
    stencil = rows()
    forwarding(stencil)
    for mask in (140, 115, 156):
        worlds = [launch(mask, requests) for requests in range(4)]
        for _ in range(700):
            worlds = [advance(z, stencil) for z in worlds]
            for i in range(2):
                halves = [{k: v for k, v in z.items() if (k[0] >= 0) == bool(i)}
                          for z in worlds]
                for flags in range(4):
                    require(halves[flags] == halves[flags & (1 << i)], "cross-talk")
        for requests, z in enumerate(worlds):
            expected = {}
            for i, (x, r, a, k) in enumerate(((-401, 7, -304, 177), (454, 238, 407, 27))):
                if requests >> i & 1:
                    if mask == 140:
                        expected.update(pair(a, k))
                elif mask != 140:
                    expected.update(pair(x, r))
            confirm(z, expected)
        print("All four read choices through tick 700 PASS for", mask)


if __name__ == "__main__":
    check()
