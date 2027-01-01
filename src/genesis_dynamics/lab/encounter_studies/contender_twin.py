"""One launch with equal field contrasts at stages zero and nine."""

from collections import defaultdict
from hashlib import sha256

import numpy as np

from .audit import OUT
from .contender import H, circuit, init, peak
from .contender_tag import AMP, BIAS, SITE, D, impulse, prediction
from .triggerport import EDGES, SH, TAU, P, U, V, contrast, inverse, require, write


def recover(probes, means):
    blocks = defaultdict(list)
    for i, (a, b) in enumerate(P):
        blocks[tuple(-V[a] - V[b])].append(i)
    w = np.zeros((*SH, 28))
    gain = 1 / 1.035
    pre = probes * (U + TAU) / (means + TAU)
    reports = []
    for loc, cols in blocks.items():
        mat = EDGES[:, cols]
        r = (pre[0][loc] - pre[1][loc]) / (gain - 1)
        x, _, rank, sing = np.linalg.lstsq(mat, r, rcond=None)
        w[loc][cols] = x
        reports.append(
            {
                "offset": loc,
                "cols": cols,
                "rank": rank,
                "smin": sing.min(),
                "error": peak(mat @ x - r),
            }
        )
    return inverse(w)[0, 0, 0], reports


def main():
    g = circuit()
    step, data = g.compile()
    require(
        data["sha"]
        == "b535aec98b567841e597b2e4e34bb9a165f5e52c490e20b0819d43e67f74d994",
        "wire",
    )
    mask = np.full(SH, 6)
    mask[SITE] = D
    X = np.repeat((mask[..., None] == np.arange(7))[..., None], 8, -1) * H
    w = np.zeros((*SH, 28))
    w[SITE] = BIAS * EDGES[D]
    b = inverse(w)
    G = impulse()
    runs = []
    saved = {}
    for name, s, z in [
        ("plus", 1, b + AMP * G),
        ("minus", -1, b - AMP * G),
        ("random", 0, np.random.default_rng(39117).uniform(-1e-5, 1e-5, (*SH, 28))),
    ]:
        raw = init(g, X, np.concatenate((z, np.zeros((*SH, 1))), -1))
        i = g.banks[0]
        raw[0, 0, 0, i : i + 56] += 0.01
        j = g.banks[9]
        raw[..., j : j + 56 : 2] += z
        raw[..., j + 1 : j + 56 : 2] -= z
        probes = []
        means = []
        fires = []
        hs = []
        for t in range(1, 7):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            h = raw[..., g.h : g.h + 6]
            fires.extend([[t, *ix, h[tuple(ix)]] for ix in np.argwhere(h > 0)])
            if t in (2, 3):
                start = g.gated[3] - 12
                probes.append(contrast(raw, start, 6))
                means.append(
                    (
                        raw[..., start : start + 12 : 2]
                        + raw[..., start + 1 : start + 12 : 2]
                    )
                    / 2
                )
            if t in (5, 6):
                hs.append(h[SITE][D])
        probes = np.array(probes)
        means = np.array(means)
        retrieved, blocks = recover(probes, means)
        saved[name + "_field"] = z
        saved[name + "_probes"] = probes
        saved[name + "_means"] = means
        record = {
            "name": name,
            "field_norm": np.linalg.norm(z),
            "reads": probes[(slice(None), *SITE, D)].tolist(),
            "hs": hs,
            "fires": fires,
            "blocks": blocks,
            "origin": z[0, 0, 0].tolist(),
            "reconstruction": retrieved.tolist(),
            "max_error": peak(retrieved - z[0, 0, 0]),
        }
        if s:
            record["prediction"] = [
                prediction(delta, s, BIAS)["h"] for delta in (0.01, 0)
            ]
        runs.append(record)
        print(name, record["reads"], hs, record["max_error"], flush=True)
    path = OUT / "contender_twin.npz"
    np.savez_compressed(path, **saved)
    write(
        "contender_twin",
        dict(
            **data,
            runs=runs,
            raw=path.name,
            sha256=sha256(path.read_bytes()).hexdigest(),
            seed=39117,
            scope="Single trajectory per trial. t2 tagged, t3 reference. Six signed projections and paired means per destination. Reconstruct initial origin by shift blocks and inverse Z.",
        ),
    )
    for r in runs:
        require(
            len(r["blocks"]) == 19
            and sum(x["rank"] for x in r["blocks"]) == 28
            and r["max_error"] < 1e-12,
            "inversion",
        )
        if "prediction" in r:
            require(peak(np.array(r["prediction"]) - r["hs"]) < 1e-14, "fires")


if __name__ == "__main__":
    main()
