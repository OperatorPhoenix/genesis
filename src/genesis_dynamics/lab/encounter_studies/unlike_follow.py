"""Free translations and phases per observation, four consecutive high/low samples.
Record absolute native ticks, including unclosed episodes. Separate diagnostic branches.
"""

import json

import numpy as np

from .unlike_pair import (
    OUT,
    N,
    main,
    materialize,
    prepare,
    remove,
    require,
    rule,
    views,
)
from .unlike_read import read

END = 4096
CUT = 1024
SIZE = 2 * END + 256
MID = SIZE // 2
SITE = np.arange(SIZE) - MID


def groups(loss, start):
    hits = []
    for i, (lo, hi) in enumerate(
        zip(
            np.lib.stride_tricks.sliding_window_view(loss, 4).min(1),
            np.lib.stride_tricks.sliding_window_view(loss, 4).max(1),
            strict=True,
        )
    ):
        if hits and hits[-1][1] is None:
            if hi < 0.05:
                hits[-1][1] = start + 2 * i
        elif lo > 0.10:
            hits.append([start + 2 * i, None])
    return hits


def fit(a, i, start):
    from .pair_clocks import template

    refs = np.stack(
        [(template(256, t, 0)[3][:, 64:192] ** 2).sum(0) for t in range(0, 8, 2)]
    )
    mass = refs[0].sum()
    z = a[i::2, 3:5]
    p = (z * z).sum(1) / mass
    # For shifts beyond [-48,64], template mass inside [-32,48] is at most tail.
    tail = refs[:, abs(np.arange(-64, 64)) >= 16].sum(1).max() / mass
    central = p[:, 96:177].sum(1)
    require(central.min() - tail > 0.06, "exterior alternative")
    best = np.full(len(p), 2.0)
    phase = np.zeros(len(p))
    center = np.zeros(len(p))
    for k, ref in enumerate(refs):
        q = ref / mass
        for j in range(-48, 65):
            part = p[:, 64 + j : 192 + j]
            loss = abs(part - q).sum(1) + 1 - part.sum(1)
            better = loss < best
            best[better] = loss[better]
            phase[better] = 2 * k
            center[better] = j
    require(np.all(best < 2 * (central - tail)), "global best")
    require(min(abs(best - 0.1).min(), abs(best - 0.05).min()) > 1e-10, "threshold")
    return {
        "ticks": groups(best, start + i),
        "end": best[-1],
        "range": [best.min(), best.max()],
    }, np.column_stack((best, center, phase))


def follow(fn, csr, z, start, end):
    data = np.empty((end - start + 1, 7, 256))
    stats = []
    scratch = np.empty_like(z)
    stock = (z[3:].reshape(2, 2, -1, 2) ** 2).sum((1, 2))
    drift = err = 0.0
    for t in range(start, end + 1, 2):
        if t == CUT:
            saved = z.copy()
        if t in (start, end - 8):
            rails = materialize(views(z[:, MID - 64 : MID + 64]))
            anchor = t
        data[t - start] = z[:, MID - 128 : MID + 128]
        if t == end:
            break
        require(fn(SIZE, 2, z, scratch) == 1, "positive branch")
        data[t - start + 1] = scratch[:, MID - 128 : MID + 128]
        for step, x in enumerate((scratch, z), 1):
            if t - anchor < 8:
                rails = csr.step(rails.ravel()).reshape(128, 23)
                err = max(
                    err,
                    float(
                        abs(rails - materialize(views(x[:, MID - 64 : MID + 64])))[
                            8:-8
                        ].max()
                    ),
                )
            p = (x[3:].reshape(2, 2, -1) ** 2).sum(1)
            if step == 1:
                p = p[::-1]
            stats.append(
                np.column_stack(
                    (
                        p @ SITE,
                        p[:, MID + 10 :].sum(1),
                        p[:, : MID - 128].sum(1) + p[:, MID + 128 :].sum(1),
                    )
                )
            )
        current = (z[3:].reshape(2, 2, -1, 2) ** 2).sum((1, 2))
        drift = max(
            drift,
            float(abs(current - (stock[:, ::-1] if (t + 2) % 4 else stock)).max()),
        )
    require(drift < 1e-9 and err < 1e-11, "stock or native residual")
    return data, np.array(stats), saved, {"stock_error": drift, "csr": err}


def run(_, fn):
    _, csr = rule(128, "base")
    z = prepare(18, 0, 1)
    pad = (SIZE - N) // 2
    x = np.pad(z, ((0, 0), (pad, pad)), mode="edge")
    rows = {}

    def case(key, state, start, stop, sides, prior=None):
        data, stats, mid, doc = follow(fn, csr, state, start, stop)
        arrays = {"states": data, "after": stats}
        if prior:
            diff = abs(data[: 2049 - start, :, 116:161] - read(prior)).max()
            require(diff < 1e-12, "original replay")
            doc["original"] = diff
        for i in sides:
            doc[str(i)], arrays[str(i)] = fit(data, i, start)
        np.savez(OUT / f"follow_{key}.npz", **arrays)
        rows[key] = doc
        print(key, [doc[str(i)]["ticks"] for i in sides], flush=True)
        return mid

    mid = case("base", x.copy(), 0, END, (0, 1), "18_0_1_both")
    for i in (0, 1):
        case(
            f"solo{i}",
            remove(x, i),
            0,
            2048,
            [i],
            "18_0_1_" + ("left" if not i else "right"),
        )
        case(f"delete{i}", remove(mid, i), CUT, END, [i], f"cut{i}")
        for sign in (-1, 1):
            q = mid.copy()
            xs = slice(3 + 2 * i, 5 + 2 * i)
            region = slice(MID + 18 * i - 4, MID + 18 * i + 5)
            c, s = np.cos(0.01), sign * np.sin(0.01)
            q[xs, region] = np.array([[c, -s], [s, c]]) @ q[xs, region]
            require(
                abs((q[3:] ** 2 - mid[3:] ** 2).reshape(2, 2, -1).sum(1)).max() < 1e-14,
                "site stock",
            )
            case(f"turn{i}_{sign}", q, CUT, END, (0, 1))
    (OUT / "follow_summary.json").write_text(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main(run)
