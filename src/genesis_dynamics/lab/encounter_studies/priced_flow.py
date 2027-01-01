"""Paired raw startup on the 881 graph. Save all section inputs for price checks."""

from hashlib import sha256

import numpy as np

from .cold_layout import arm
from .contender import H
from .screen import OUT
from .triad_chain import BOX, O, build
from .triggerport import contrast, require, write

SEED = 99819
WIDTH = 0.0001


def start(g, initial):
    rng = np.random.default_rng(SEED)
    raw = initial.copy()
    raw[..., g.x] = 0
    raw[..., g.x[6]] = H
    raw[O][g.x[6]] = 0
    raw[O][g.x[0]] = H

    def noise(shape):
        return rng.uniform(-WIDTH, WIDTH, shape)

    for block in [slice(0, g.flags), g.x, slice(g.high, g.aux + 6)]:
        raw[..., block] += noise(raw[..., block].shape)
    idx = np.concatenate(
        [np.arange(b, b + 58, 2) for b in g.banks]
        + [
            np.arange(g.gated[3] - 12, g.gated[3], 2),
            np.arange(g.y + 1, g.y + 18, 3),
            np.arange(g.turn, g.turn + 24, 2),
            np.arange(g.gate, g.gate + 28, 2),
        ]
        + [np.arange(g.gated[i], g.gated[i] + 24, 2) for i in range(3, 8)]
    )
    require(len(set(idx)) == len(idx), "distinct pairs")
    delta = noise((*BOX, len(idx)))
    raw[..., idx] += delta
    raw[..., idx + 1] += delta
    return raw, rng.uniform(-1e-6, 1e-6, (9, *BOX, 29))


def main():
    g, initial, step, info = build()
    base, extra = start(g, initial)
    saved = []
    runs = []
    for dense in (False, True):
        for sign in (1, -1):
            raw = base.copy()
            for b, v in zip(g.banks[1:], extra, strict=True):
                if dense:
                    raw[..., b : b + 58 : 2] += v
                    raw[..., b + 1 : b + 58 : 2] -= v
            b = g.banks[0]
            for site, v in [((1, 0, 0), arm(1, 2)), ((0, 1, 0), sign * arm(3, 0))]:
                raw[site][b : b + 56 : 2] += v * 0.009 / np.sqrt(8)
                raw[site][b + 1 : b + 56 : 2] -= v * 0.009 / np.sqrt(8)
            frames = []
            hits = []
            for t in range(81):
                if t:
                    raw = step.step(raw.ravel()).reshape(raw.shape)
                frames.append(raw.copy())
                h = raw[..., g.h : g.h + 6]
                hits.extend([[t, *i, h[tuple(i)]] for i in np.argwhere(h > 0)])
            data = np.stack(frames)
            require(np.isfinite(data).all() and abs(data).max() <= 1, "raw guard")
            zp = contrast(data, b, 29)
            power = np.sum(zp**2, axis=(1, 2, 3, 4))
            rolling = np.convolve(power, np.ones(10), mode="valid")
            xyz = data[:, 0, 0, 0, -3:]
            row = {
                "dense": dense,
                "sign": sign,
                "hits": hits,
                "h5": data[5, *O, g.h],
                "r60": xyz[60, 0] - xyz[60, 1],
                "x60": xyz[60, 0],
                "rolling": rolling.tolist(),
                "power": power.tolist(),
                "drift": rolling[-1] - rolling[0],
            }
            print(
                dense,
                sign,
                row["h5"],
                row["r60"],
                rolling[0],
                rolling[-1],
                row["drift"],
                len(hits),
                flush=True,
            )
            runs.append(row)
            saved.append(zp)
            path = OUT / f"priced_raw{len(runs) - 1}.npz"
            np.savez_compressed(path, raw=data)
            row.update(file=path.name, sha256=sha256(path.read_bytes()).hexdigest())
    path = OUT / "priced_flow.npz"
    np.savez_compressed(path, zp=np.stack(saved))
    write(
        "priced_flow",
        dict(
            **info,
            runs=runs,
            seed=SEED,
            width=WIDTH,
            banks=g.banks,
            h=g.h,
            file=path.name,
            sha256=sha256(path.read_bytes()).hexdigest(),
            scope="Periodic binary64. First arm positive. Origin +x only. Matched signed control and mean offsets. Dense adds independent uniform ±1e−6 main contrasts in stages 1..9. Rolling sums start at ticks 0..71. No late limit.",
        ),
    )


if __name__ == "__main__":
    main()
