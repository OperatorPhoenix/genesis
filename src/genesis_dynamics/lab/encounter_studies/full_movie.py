"""Pinned t4 sign contrasts. Replay all local windows on padded native rings."""

import numpy as np

from .fabric_freeze import OUT, ROOT, pinned
from .gap_recoil import materialize, require, rule, wave, write
from .pair_removal import views
from .survivor_graft import N, main, parents


def movie(z, st, kind):
    state = z.copy()
    if kind == "site":
        state[3:5, len(state[0]) // 2] *= -1
    if kind == "parity":
        state[3:5, ::2] *= -1
    v = materialize(views(state))
    hist = []
    for t in range(33):
        require(v[:, :22].min() > 0, "positive rails")
        a, b = wave(v[:, :8]), wave(v[:, 8:16])
        r, s = (v[:, 0] - v[:, 1]) / 2, (v[:, 8] - v[:, 9]) / 2
        hist.append(np.stack([(a * a).sum(0), (b * b).sum(0), v[:, 22], r, s, *a, *b]))
        v = st.step(v.ravel()).reshape(v.shape)
    return np.array(hist)


def run(march, fn):
    spec = pinned(
        ROOT / "work/geodesic_correspondence/fullmovie/audit.json",
        "9eb9f1cebdb00f49903ad60ab5ada89b44d203ff3361361e861e372a1eaa2d9f",
    )
    csr, st = rule(256, "base")
    rows = []
    for case in spec["rows"]:
        _, tick, side, _ = case["case"].split("_")
        i = N // 2 + int(side)
        z = parents(march, int(tick), int(side))[1][:, i - 128 : i + 128]
        with np.load(OUT / (case["case"] + ".npz"), allow_pickle=False) as data:
            local = data["local"]
        require(np.array_equal(z[:, 120:137], local[0]), "seed")
        base, site, parity = [movie(z, st, k) for k in ("base", "site", "parity")]
        replay = float(abs(base[:, [3, 4, 2, 5, 6, 7, 8], 120:137] - local[:33]).max())
        delta = site - base
        mask = np.array([126, 128, 130])
        predicted = np.zeros(256)
        predicted[mask] = case["power4"]
        errors = {
            "pre": float(abs(delta[:4, 0]).max()),
            "h": float(abs(delta[:5, 2]).max()),
            "four": float(abs(delta[4, 0] - predicted).max()),
            "parity": float(abs((parity - base)[:, :5]).max()),
            "replay": replay,
        }
        require(max(errors.values()) < 1e-12, "control")
        rows.append(
            {
                "case": case["case"],
                "errors": errors,
                "observed": delta[4, 0, mask].tolist(),
                "predicted": case["power4"],
                "field5": float(abs(delta[5, 2]).max()),
            }
        )
        print(rows[-1])
    write("full_movie", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    main(run)
