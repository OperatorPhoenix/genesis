"""Two simultaneous flashes. A full joint diagnostic, including trigger cross terms."""

import itertools

import numpy as np

from .flash_offset import (
    materialize,
    r,
    radius,
    require,
    rule,
    s,
    transport,
    velocity,
    wave,
    write,
)

N = 560
J = np.arange(N) - N // 2


def cases():
    for L, xi, sig in itertools.product(range(3, 11), (1, -1), (1, -1)):
        yield L, xi, sig, 0.5, 1.02
    yield 5, 1, -1, 0.01, 1.005


def launch(L, xi, sig, p, lam):
    f = 2**-20 * (lam * lam - 1)
    v = np.array([2 - f, 1 + 2 * f]) / np.sqrt(5 * (1 + f * f))
    D = np.array([3.0, -1]) / np.sqrt(10.0)
    a = np.zeros((2, N))
    for j, w, d in [
        (0, v, D),
        (L, sig * np.array([-v[1], v[0]]), xi * np.array([-D[1], D[0]])),
    ]:
        a[:, N // 2 + j] = lam * d
        a[0, N // 2 + j - 1] = p * (0.6 * w[0] + 0.8 * w[1])
        a[1, N // 2 + j + 1] = p * (-0.8 * w[0] + 0.6 * w[1])
    return materialize(
        (np.full(N, r), np.full(N, s), np.zeros(N), a * radius, np.zeros_like(a))
    )


def metrics(z):
    l, b = np.roll(z, 1, 1), np.roll(z, -1, 1)
    t = transport(z) - 0.3 * (l + b)
    g = 0.3 * (b - l)
    e = 0.5 * (t * t + g * g + 0.64 * z * z).sum(0)
    return np.array([e.sum(), -(t * g).sum(), J @ e, (z * z).sum()])


def trial(st, args):
    L, _xi, _sig, _p, _lam = args
    state = launch(*args)
    idx = (L - np.arange(N)) % N
    guard = 1.0
    log = []
    events = []
    err = np.zeros(7)
    for t in range(257):
        guard = min(guard, float(state[:, :22].min()))
        h = state[:, 22]
        if h.any():
            active = np.flatnonzero(h)
            events.append([t, J[active].tolist(), h[active].tolist()])
        z = wave(state[:, :8] if t % 2 == 0 else state[:, 8:16]) / radius
        power = (z * z).sum(0)
        require(power[[0, -1]].max() < 1e-16 and not h[[0, -1]].any(), "halo")
        err[:2] = np.maximum(
            err[:2], [abs(power - power[idx]).max(), abs(h - h[idx]).max()]
        )
        if t % 2 == 0:
            m = metrics(z)
            if t == 0:
                free = metrics(transport(z))
                initial = m
            err[2:5] = np.maximum(
                err[2:5], [abs(m[1]), abs(m[2] / m[0] - L / 2), abs(m[3] - initial[3])]
            )
            if t in (0, 2, 4, 8, 16, 32, 64, 128, 256):
                V = velocity(z) * m[3]
                err[5] = max(err[5], abs(V))
                log.append([t, *m.tolist(), float(V)])
            if t == 2:
                err[6] = abs(m - free).max()
        if t < 256:
            state = st.step(state.ravel()).reshape(state.shape)
    require(guard > 0, "active")
    return {
        "args": args,
        "guard": guard,
        "events": events,
        "log": log,
        "errors": err.tolist(),
        "free": free.tolist(),
    }


def run():
    _, st = rule(N, "base")
    rows = []
    for args in cases():
        q = trial(st, args)
        rows.append(q)
        print(
            args,
            len(q["events"]),
            q["log"][1][-1] - q["log"][0][-1],
            q["errors"][:2],
            flush=True,
        )
        write("flash_pair", {"rows": rows})


if __name__ == "__main__":
    run()
