"""Independent high precision V on the whole compact launch and first response."""

import mpmath as mp

from .flash_pair import cases
from .graft_review import read, require, write


def quantities(z):
    a, b = mp.mpf(3) / 5, mp.mpf(4) / 5
    lo, hi = min(z) - 1, max(z) + 2
    time = {}
    grad = {}
    E = P = M = V = mp.mpf(0)
    for i in range(lo, hi):
        x, y = z.get(i - 1, (0, 0))
        X, Y = z.get(i + 1, (0, 0))
        dx, dy = a * (X - x) / 2, a * (Y - y) / 2
        grad[i] = (dx, dy)
        time[i] = (-dx - b * Y, dy + b * x)
        energy = (
            sum(t * t for t in time[i] + grad[i])
            + b * b * sum(t * t for t in z.get(i, ()))
        ) / 2
        E += energy
        M += i * energy
        P -= sum(t * g for t, g in zip(time[i], grad[i]))
    for i, ti in time.items():
        for j, gj in grad.items():
            if (i - j) % 2 == 0:
                V -= sum(t * g for t, g in zip(ti, gj)) / (b * 9 ** (abs(i - j) // 2))
    return E, P, M, V


def predict(L, xi, sigma, p, lam):
    p, lam = (mp.mpf(str(x)) for x in (p, lam))
    a, b = mp.mpf(3) / 5, mp.mpf(4) / 5
    f = (lam * lam - 1) / 2**20
    d = 2 * f / (1 + f * f)
    v = (2 - f + 1j * (1 + 2 * f)) / mp.sqrt(5 * (1 + f * f))
    D = (3 - 1j) / mp.sqrt(10)
    z = {}
    for j, vv, dd in ((0, v, D), (L, 1j * sigma * v, 1j * xi * D)):
        w = p * vv * (a - 1j * b)
        z[j - 1] = (w.real, 0)
        z[j + 1] = (0, w.imag)
        z[j] = (lam * dd.real, lam * dd.imag)
    free = {}
    for j in range(-2, L + 3):
        w = (a + 1j * b) * (z.get(j - 1, (0, 0))[0] + 1j * z.get(j + 1, (0, 0))[1])
        free[j] = (w.real, w.imag)
    out = free.copy()
    for j in (0, L):
        x, y = out[j]
        w = (x + 1j * y) * (1 - 1j * f) / (1 + 1j * f)
        out[j] = w.real, w.imag
    before = quantities(z)
    ref = quantities(free)
    after = quantities(out)
    delta = [x - y for x, y in zip(after, ref)]
    require(abs(before[3] - ref[3]) < mp.mpf("1e-60"), "V free")
    return {
        "before": [float(q) for q in before],
        "delta": [float(q) for q in delta],
        "formula": float(-2 * sigma * p * p * d * (b / a) * mp.mpf(9) ** (-(L // 2)))
        if L % 2 == 0
        else None,
    }


def run():
    rows = []
    with mp.workdps(80):
        for row, args in zip(read("flash_pair"), cases(), strict=True):
            L, xi, sig, _p, _lam = args
            require(tuple(row["args"]) == args, "cases")
            q = predict(*args)
            events = row["events"]
            flash = len(events) == 1 and events[0][:2] == [1, [0, L]]
            log = row["log"]
            observed = log[1][-1] - log[0][-1]
            delta = q["delta"]
            expected = q["formula"]
            require(row["guard"] > 0 and events[0][:2] == [1, [0, L]], "launch")
            absolute = max(
                abs(log[i][-1] - q["before"][-1] - i * delta[-1]) for i in (0, 1)
            )
            require(absolute < 1e-11, "joint velocity")
            if L >= 4:
                require(
                    max(map(abs, delta[:3])) < 1e-60 and row["errors"][-1] < 1e-10,
                    "free E P moment",
                )
            if expected is not None:
                require(abs(delta[-1] - 2 * expected) < 1e-24, "factor two")
            if L % 2 and xi == -sig:
                require(max(row["errors"][:6]) < 1e-9, "mirror")
            if L % 2 == 0 or xi == 1:
                print(args, flash, delta, expected, observed, flush=True)
            rows.append(
                dict(
                    **q,
                    args=args,
                    absolute=absolute,
                    events=events,
                    original_even_hit=None
                    if expected is None
                    else abs(delta[-1] - expected) < 1e-24,
                    one=flash,
                    observed=observed,
                    error=abs(observed - delta[3]),
                    even_error=None if expected is None else abs(expected - delta[3]),
                    mirror=L % 2 == 1 and xi == -sig,
                    errors=row["errors"],
                )
            )
    write("flash_selection", {"rows": rows})


if __name__ == "__main__":
    run()
