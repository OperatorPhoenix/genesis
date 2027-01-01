"""Point response with matched spectator preparations, in threshold units."""

import numpy as np

from .flash import wave
from .flash_rank import (
    OUT,
    F,
    blank,
    build,
    h,
    local,
    native,
    radius,
    require,
    totals,
    transport,
    write,
)


def energy(z):
    e = F(41, 50) * (z * z).sum() - F(9, 50) * (z * np.roll(z, 2, axis=1)).sum()
    require(totals(z)[1] == e, "current parity")
    return e


def prepare(side, lit, probe):
    z = blank()
    x = F(int(probe), 100)
    z[0, 0] = x
    for i in [-2, 2]:
        z[:, i] = [F(41, 9) * x, side * x]
    a, b = z
    prior = np.stack(
        (np.roll((3 * a + 4 * b) / 5, -1), np.roll((-4 * a + 3 * b) / 5, 1))
    )
    require((transport(prior) == z).all() and not prior[:, ::2].any(), "odd preimage")
    source = local(F(0), F(0))
    if not lit:
        source *= F(99, 101)
    return source + prior


def test(st, side, lit=True, probe=True):
    a = prepare(side, lit, probe)
    z = transport(a)
    require(energy(a) == energy(z), "free")
    H = h if lit else F(0)
    co, si = (1 - H * H) / (1 + H * H), 2 * H / (1 + H * H)
    x = z[:, 0]
    y = [[co, -si], [si, co]] @ x
    variations = {}
    for name, target in (("turn", y), ("erase", 0 * x), ("half", x / 2)):
        after = z.copy()
        after[:, 0] = target
        d = target - x
        de = energy(after) - energy(z)
        require(de == F(41, 50) * (d @ d) - F(9, 25) * side * x[0] * d[1], "square")
        variations[name] = str(de)
    frames = []
    events = native(
        st,
        a.astype(float),
        return_frame=lambda state: frames.append(wave(state[:, :8]) / radius),
    )
    expected = np.zeros((2, 128))
    expected[:, 32:96] = np.roll(z.astype(float), 8, axis=1)
    expected[:, 40] = y.astype(float)
    err = float(abs(frames[0] - expected).max())
    require(err < 1e-12 and len(events) == int(lit), "native")
    if lit:
        require(
            events[0][:2] == [1, 0] and abs(events[0][2] - float(h)) < 1e-15, "flash"
        )
    print(side, lit, probe, frames[0][:, 40], err, float(F(variations["turn"])), events)
    return {
        "side": side,
        "lit": lit,
        "probe": probe,
        "events": events,
        "measured": frames[0][:, 40].tolist(),
        "target": list(map(str, y)),
        "error": err,
        "delta": variations,
    }


def run():
    OUT.mkdir(parents=True, exist_ok=True)
    csr, st = build(128)
    rows = [test(st, i) for i in (-1, 0, 1)]
    rows.append(test(st, 0, probe=False))
    require(all(q["events"] == rows[0]["events"] for q in rows), "matched field")
    rows.extend(test(st, i, lit=False) for i in (-1, 0, 1))
    signs = [F(q["delta"]["turn"]) for q in rows]
    require(signs[0] > signs[1] > 0 > signs[2] and not any(signs[3:]), "signs")
    write("passive", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    run()
