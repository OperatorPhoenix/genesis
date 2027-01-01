"""Native controls for strobe support versus small, same-sign amplitude wakes."""

import json

import numpy as np

from .fabric_native import (
    OUT,
    A,
    advance,
    frame,
    generation,
    require,
    vacuum,
    write,
)
from .guide import bits, coords, history
from .plane import build


def run():
    csr, st = build(112)
    z = np.load(OUT / "fabric_patch.npy")
    guide = json.loads((OUT / "fabric_launch.json").read_text())
    w = json.loads((OUT / "plane.json").read_text())["worlds"][0]
    h = history(bits(w[0]), 121)

    def mask(t):
        m = np.zeros(z.shape, bool)
        for start, i, j, vx, vy in guide["jets"]:
            for p in (0, 2):
                for q in (0, 2):
                    m[j + 16 + (t - start) * vy + p, i + 184 + (t - start) * vx + q] = (
                        True
                    )
        require(m.sum() == 16, "separate")
        return m

    vac = vacuum(np.arange(-184, -72), np.arange(-16, 96))
    removed = z.copy()
    removed[mask(109)] *= -1
    facts = []
    a, b = frame(z), frame(removed)
    for t in range(109, 122):
        sl = np.s_[24:-24, 24:-24, 0]
        m = mask(t)[24:-24, 24:-24]
        delta = a[sl] - b[sl]
        require(np.array_equal(abs(delta) > 1e-12, m), "support")
        ref = vac.copy()
        for i, j in coords(h[t]):
            if -184 <= i < -72 and -16 <= j < 96:
                ref[j + 16, i + 184] *= -1
        require(np.array_equal(np.sign(a[sl]), ref[24:-24, 24:-24]), "unmodified")
        facts.append(
            [t, float(abs(delta[~m]).max()), float(abs(abs(delta[m]) - 2 * A).max())]
        )
        if t < 121:
            for v in (a, b):
                target = generation(v[:, :, 0])
                v[:] = advance(st, v)
                require(abs(v[:, :, 0] - target).max() < 2e-14, "physical parity")
    # Independent launch on ordinary vacuum. Vary one magnitude only.
    vac = vacuum(np.arange(112), np.arange(112))
    baseline = A * vac
    baseline[48:51:2, 49:52:2] *= -1
    controls = []
    for val in [A, A - 0.009, 1e-6, 0]:
        state = baseline.copy()
        state[48, 49] = -val * vac[48, 49]
        v = frame(state)
        rows = []
        for t in range(13):
            m = np.zeros(z.shape, bool)
            m[48 + 2 * t : 51 + 2 * t : 2, 49 - 2 * t : 52 - 2 * t : 2] = True
            actual = v[:, :, 0] * vac
            err = abs(actual - np.where(m, -A, A))
            rows.append(
                [
                    t,
                    int(np.count_nonzero((actual < 0) != m)),
                    float(err[~m].max()),
                    int((err > 1e-12).sum()),
                    float(err.max()),
                ]
            )
            if t < 12:
                v = advance(st, v)
        print(val, rows[1], rows[-1], flush=True)
        controls.append(rows)
    require(all(r[1] == 0 for r in controls[1]) and controls[1][1][2] > 1e-6, "tail")
    print(max(r[1] for r in facts), max(r[2] for r in facts))
    write("fabric_tail", {"csr": csr.csr_sha256, "facts": facts, "controls": controls})


if __name__ == "__main__":
    run()
