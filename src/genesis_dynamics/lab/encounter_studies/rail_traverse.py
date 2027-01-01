"""Reduced spatial repeated flights, zero carrier on the periodic 3-cube."""

import json

import mpmath as mp
import numpy as np

from .audit import OUT
from .rail_async import P, panel, require, write
from .wavework import V


def step(state):
    f, g, m, n, b, h = state
    u = mp.mpf(6) / 55
    tau = mp.mpf(2) ** -20
    a = u + tau
    hits = []

    def pair(x, d, knee=False):
        den = 1 + d
        z = x / den
        e = -a * d / den
        if not knee:
            require((u + e - abs(z)).min() > 0, "interior rows")
            return z, e
        miss = abs(z) - u - e
        require(miss.max() < 2 * tau, "no negative rails")
        hits.append(sum(1 << i for i, t in enumerate(miss.flat) if t > 0))
        lift = np.maximum(miss, 0) / 2
        return z - np.sign(z) * lift, e + lift

    def zero(d):
        return -a * d / (1 + d)

    def product(x, y):
        return u * (x + y) + x * y

    def split(x, d):
        return [
            pair(
                (x + sum(np.roll(x, -j, (0, 1, 2)) for j in group)) / 4,
                (d + sum(np.roll(d, -j, (0, 1, 2)) for j in group)) / 4,
            )
            for group in (V[:3], V[3:6])
        ]

    f1, m1 = pair(f, m)
    f2, m2 = pair(f1, m1)
    f3, m3 = pair(f2, m2)
    f4, m4 = pair(f3, m3)
    lag, n1 = pair(f4, m4)
    g1, j1 = pair(g, n)
    g2, j2 = pair(g1, j1)
    g3, j3 = pair(g2, j2)
    b1 = zero(b)
    b2 = zero(b1)
    b3 = zero(b2)
    b4 = zero(b3)
    h4 = zero(zero(zero(zero(h))))
    (x, k), (y, l) = split(f, m)
    pf, d = pair((x + y) / 2, (k + l) / 2)
    pb = zero(
        sum(
            zero((b + sum(np.roll(b, -j, (0, 1, 2)) for j in group)) / 4)
            for group in (V[:3], V[3:6])
        )
        / 4
    )
    N, dn = pair(f2 + pf, m2 + d + 2 * product(b2, pb), True)
    T, dt = pair(N, dn + (2 + 6 * u) * product(b3, b3), True)
    S, ds = pair(f3 + g3 / 2, m3 + j3 / 2)
    out, mo = pair(2 * (T - S), 2 * (dt + ds))
    bo = zero(2 * zero(zero(pb)) + h4 + 2 * product(b4, dt))
    return np.stack([out, lag, mo, n1, bo, zero(b4)]), hits


def modes(s):
    # Degree-three spectral projectors. DC is handled by affine translation.
    eig = [1 - mp.mpf(3) * i / 8 for i in range(4)]
    for c in eig[1:]:
        z = s
        for d in eig:
            if d != c:
                z = (P(z) - d * z) / (c - d)
        yield c, z


def free(state, sign):
    A = mp.mpf(3) / 55
    f, g = state[:2]
    v = (f - g).mean()
    require(sign * v < 0, "departure")
    terms = list(modes(state[:2]))
    amp = sum((abs(x) + abs(y)).max() / mp.sqrt(1 - c * c) for c, (x, y) in terms)
    clearance = A - abs(f.mean()) - amp
    if clearance <= 0:
        return None
    count = int(mp.floor((A + sign * f.mean() - amp) / abs(v))) - 2
    require(count > 1000, "long flight")

    def evolve(k):
        f0 = f.mean() + v * k
        x = np.full(f.shape, f0, dtype=object)
        for c, (z, l) in terms:
            t = mp.acos(c)
            x += (mp.sin((k + 1) * t) * z - mp.sin(k * t) * l) / mp.sin(t)
        return x

    require(
        abs(evolve(1) - (2 * P(f) - g)).max() < mp.mpf("1e-70"), "Fourier orientation"
    )
    y = state.copy()
    y[2:] = mp.mpf(0)
    y[0], y[1] = evolve(count), evolve(count - 1)
    return y, count, amp, clearance


def launch(index):
    x, _ = panel(3)
    z = np.vectorize(lambda v: mp.mpf(float(v)) / 10**8, otypes=[object])(x[:, index])
    z[:2] += mp.mpf(3) / 55
    return z


def trial(index, cut):
    state = launch(index)
    clock = 0
    result = []
    for leg in range(4):
        hits = []
        sign = (-1) ** leg
        incoming = (state[0] - state[1]).mean()
        for j in range(1000):
            state, k = step(state)
            if any(k):
                hits.append([clock, *k])
            clock += 1
            if not hits or clock - hits[-1][0] <= cut:
                continue
            skip = free(state, sign)
            if skip is None:
                continue
            speed = (state[0] - state[1]).mean()
            residual = abs(state[2:]).max()
            field = state[:2].copy()
            state, count, amp, margin = skip
            result.append(
                {
                    "hits": hits,
                    "speed": speed,
                    "gain": -speed / incoming,
                    "tail": residual,
                    "skip": count,
                    "margin": margin,
                    "amp": amp,
                    "clock": clock,
                    "field": field,
                }
            )
            clock += count
            break
        else:
            raise ValueError("contact cap")
    return result


def main():
    mp.mp.dps = 95
    src = json.loads((OUT / "rail_async.json").read_bytes())["3"]["native"]
    cases = []
    for index in (7, 11):
        x = launch(index)
        # Compare a continuous native prefix including the complete first encounter.
        raw = next(d for d in src if d["index"] == index and d["r"] == 1e-8)
        u = json.loads((OUT / "rail_async.json").read_bytes())["3"]["summary"][
            "correction"
        ]
        err = 0.0
        for row in raw["trace"]:
            speed = (x[0] - x[1]).mean() + sum(
                w * y.mean() for w, y in zip(u[2:], x[2:], strict=True)
            )
            err = max(err, abs(float(speed * 10**8) - row["native_speed"]))
            x, h = step(x)
            require(
                [m.bit_count() for m in h] == row["hits"] and not any(row["disagree"]),
                "native masks",
            )
        require(err < 1e-5, "native speeds")
        short = trial(index, 40)
        long = trial(index, 60)
        rows = []
        for left, right in zip(short, long, strict=True):
            require(left["hits"] == right["hits"], "cutoff masks")
            lag = right["clock"] - left["clock"]
            f, g = left.pop("field")
            for _ in range(lag):
                f, g = 2 * P(f) - g, f
            delta = abs(np.stack([f, g]) - right.pop("field")).max()
            row = {
                k: mp.nstr(v, 36) if isinstance(v, mp.mpf) else v
                for k, v in right.items()
            }
            row.update(
                delta=mp.nstr(delta, 8),
                early_tail=mp.nstr(left["tail"], 8),
                speed_error=mp.nstr(abs(left["speed"] - right["speed"]), 8),
            )
            print(
                index,
                len(rows),
                right["hits"][0][0],
                len(right["hits"]),
                float(right["gain"]),
                row["delta"],
                row["early_tail"],
                flush=True,
            )
            rows.append(row)
        cases.append({"index": index, "peak_native_speed_error": err, "rows": rows})
    write(
        "rail_traverse",
        {
            "cases": cases,
            "dps": mp.mp.dps,
            "scope": "Side three, rail_async indices at r=1e-8. Reduced nonlinear contact, discard remaining means after at least 40 or 60 clear steps, free spectral flight. Absolute hit sections and two bit masks. Last skip prospective only. Numerical comparison, no interval or all-time guarantee.",
        },
    )


if __name__ == "__main__":
    main()
