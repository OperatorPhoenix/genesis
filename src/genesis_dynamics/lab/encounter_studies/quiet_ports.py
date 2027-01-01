"""Outgoing A ports for exterior prediction. Hold farther wave and budgets separately."""

import hashlib
import json

import numpy as np

from .clock_challenge import OUT
from .cold_screen import classes, prepare
from .gap_recoil import fixed, materialize, rule
from .pair_clocks import kick, mix, require, step, write

N = 4096
J = np.arange(N) - N // 2


def cold():
    seed = json.loads((OUT / "cold_screen.json").read_text())["rows"][83]
    a, b = prepare(seed, N)
    _, r, _, s = fixed(0)
    return (
        np.full(N, r),
        np.full(N, s),
        np.zeros(N),
        np.stack([a.real, a.imag]),
        np.stack([b.real, b.imag]),
    )


def run(verify=False):
    _, st = rule(256, "base")
    weak = cold()
    weak[3][:] *= 0.01
    inputs = []
    scores = []
    for label, base, mid, d in (
        ("cold83", cold(), 0, 496),
        ("weak83", weak, 0, 32),
        ("pair24", mix(N, 24, 2), 12, 48),
    ):
        offset = J - mid
        exterior = abs(offset) > d
        require(
            not base[4].any() and np.linalg.norm(base[3][:, N // 2]) > 0,
            "occupied launch",
        )
        init = base[3][:, exterior]
        positions = offset[exterior]
        ix = np.flatnonzero((init != 0).any(0))
        budget = classes(base[3][0] + 1j * base[3][1], base[4][0] + 1j * base[4][1], 0)
        data = {
            "name": label,
            "mid": mid,
            "d": d,
            "classes": budget.tolist(),
            "initial": np.column_stack([positions[ix], init[:, ix].T]).tolist(),
            "ports": [],
        }
        track = {"name": label, "readings": []}
        pair = [base, kick(base, N // 2, 0.01)]
        require(np.array_equal(pair[1][3][:, exterior], init), "matched exterior")
        err = 0.0
        margin = 1.0
        native = 0.0
        for t in range(1601):
            for q in pair:
                r, s, h, a, b = q
                margin = min(
                    margin,
                    float(1.19 - max(abs(a).max(), abs(b).max())),
                    float(min(r.min(), s.min()) - 0.01),
                )
                require(not h[abs(offset) >= d].any(), "active exterior")
                err = max(
                    err,
                    float(
                        abs(
                            classes(a[0] + 1j * a[1], b[0] + 1j * b[1], t) - budget
                        ).max()
                    ),
                )
            if t % 2 == 0:
                z = np.stack([q[3] for q in pair])
                c = N // 2 + mid
                data["ports"].append(
                    [
                        t,
                        *np.column_stack([z[:, 0, c + d], z[:, 1, c - d]])
                        .ravel()
                        .tolist(),
                    ]
                )
                far = z[:, :, [c + d + 8, c - d - 8, c + d + 32, c - d - 32]]
                out = z[:, :, exterior]
                track["readings"].append(
                    [
                        t,
                        far.tolist(),
                        (out**2).sum((1, 2)).tolist(),
                        float(((out[1] - out[0]) ** 2).sum()),
                    ]
                )
            if t in (0, 784, 1584):
                sl = slice(N // 2 - 128, N // 2 + 128)
                check = materialize(pair[1])[sl].copy()
                start = t
            if 0 < t - start <= 16:
                check = st.step(check.ravel()).reshape(check.shape)
                native = max(
                    native,
                    float(abs(check[16:-16] - materialize(pair[1])[sl][16:-16]).max()),
                )
            pair = [step(q) for q in pair]
        require(margin > 0 and err < 1e-10 and native < 1e-12, "guards")
        data.update(error=err, margin=margin, native=native)
        print(label, budget, err, native, len(ix))
        inputs.append(data)
        scores.append(track)
    if verify:
        return inputs
    for name, rows in (("quiet_ports", inputs), ("quiet_scores", scores)):
        write(name, {"rows": rows})
        print(name, hashlib.sha256((OUT / (name + ".json")).read_bytes()).hexdigest())


if __name__ == "__main__":
    run()
