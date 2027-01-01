"""Matched rotations in solo and paired histories. Local lag changes angles only."""

import json

import numpy as np

from .unlike_follow import (
    CUT,
    END,
    MID,
    OUT,
    SIZE,
    N,
    fit,
    follow,
    main,
    prepare,
    remove,
    require,
    rule,
)


def rotate(z, i, angle):
    q = z.copy()
    region = slice(MID + 18 * i - 4, MID + 18 * i + 5)
    bank = slice(3 + 2 * i, 5 + 2 * i)
    x, y = z[bank, region]
    c, s = np.cos(angle), np.sin(angle)
    q[bank, region] = c * x - s * y, s * x + c * y
    require(
        abs((q[3:] ** 2 - z[3:] ** 2).reshape(2, 2, -1).sum(1)).max() < 1e-14,
        "site power",
    )
    return q


def gain(fn, z, q):
    states = [z.copy(), q.copy()]
    odd = [np.empty_like(z) for _ in states]

    def measure(pair):
        e = ((pair[0] - pair[1]) ** 2).sum(1)
        return np.sqrt([e.sum(), e[:3].sum(), e[3:5].sum(), e[5:].sum()])

    log = [measure(states)]
    for _ in range(CUT, END, 2):
        for x, y in zip(states, odd, strict=True):
            require(fn(SIZE, 2, x, y) == 1, "guard")
        log.extend((measure(odd), measure(states)))
    v = np.asarray(log)
    v[1::2, 2:] = v[1::2, 2:][:, ::-1]
    return v / v[0, 0]


def run(march, fn):
    _, csr = rule(128, "base")
    pad = (SIZE - N) // 2
    base = np.pad(prepare(18, 0, 1), ((0, 0), (pad, pad)), mode="edge")
    mid = base.copy()
    march(mid, CUT - 4)
    old = mid.copy()
    march(mid, 4)
    rows = {}

    def save(key, z, start, i, orig=None, ref=None):
        data, stats, _, doc = follow(fn, csr, z.copy(), start, END)
        arrays = {"after": stats, "states": data}
        if orig:
            with np.load(OUT / f"follow_{orig}.npz") as a:
                require(np.array_equal(a["states"], data[: len(a["states"])]), "replay")
        for side in [i] if key.startswith("solo") else [0, 1]:
            doc[str(side)], arrays[str(side)] = fit(data, side, start)
        if ref is not None:
            g = gain(fn, ref, z)
            arrays["gain"] = g
            doc["delta"] = float(np.linalg.norm(z - ref))
            doc["peak"] = g.max(0).tolist()
            doc["tick"] = g.argmax(0).tolist()
            doc["end"] = g[-1].tolist()
        np.savez(OUT / f"lag_{key}.npz", **arrays)
        rows[key] = doc
        print(
            key,
            doc[str(i)]["ticks"],
            doc.get(str(1 - i), {}).get("ticks"),
            [round(doc[k][0], 3) for k in ("peak", "end") if k in doc],
            flush=True,
        )

    for i in (0, 1):
        single = remove(base, i)
        save(f"solo{i}", single, 0, i, f"solo{i}")
        march(single, CUT)
        for sign in (-1, 1):
            for key, z in [("solo", single), ("pair", mid)]:
                q = rotate(z, i, sign * 0.01)
                if key == "pair":
                    region = slice(MID + 18 * i - 4, MID + 18 * i + 5)
                    bank = slice(3 + 2 * i, 5 + 2 * i)
                    c, s = np.cos(0.01), sign * np.sin(0.01)
                    q[bank, region] = np.array([[c, -s], [s, c]]) @ z[bank, region]
                save(
                    f"{key}{i}_{sign}",
                    q,
                    CUT,
                    i,
                    f"turn{i}_{sign}" if key == "pair" else None,
                    z,
                )

        def orientation(z, side=i):
            x, y = z[
                3 + 2 * side : 5 + 2 * side, MID + 18 * side - 4 : MID + 18 * side + 5
            ]
            require(np.hypot(x, y).min() > 1e-12, "orientation")
            return np.arctan2(y, x)

        angle = orientation(old) - orientation(mid)
        save(f"delay{i}", rotate(mid, i, angle), CUT, i, ref=mid)
        rows[f"delay{i}"]["angles"] = angle.tolist()
    (OUT / "lag_summary.json").write_text(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main(run)
