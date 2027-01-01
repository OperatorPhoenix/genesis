"""Registered three-frame tests. Coordinates are unwrapped. Power includes both tails."""

import numpy as np

from .body_panel import OUT, J, require
from .graft_review import read
from .pair_removal import flat, kick, main, views, write

N = 10400
X = np.arange(N) - N // 2
ORIGINAL = {"single": (3, 33, 67), "blocks": (0, 38, 80), "chirp": (1, 46, 80)}
SCALES = (1, 2, 4, 8, 16, 32)
TRIPLES = [tuple(s * i for i in ORIGINAL["chirp"]) for s in SCALES]
TIMES = sorted(
    set(range(81)) | set(range(80, 2561, 80)) | {t for v in TRIPLES for t in v}
)


def delta(a, times):
    i, j, k = times
    return float(a[j] - ((k - j) * a[i] + (j - i) * a[k]) / (k - i))


def state(v, w):
    r = (v[:, 0] - v[:, 1]) / 2
    s = (v[:, 8] - v[:, 9]) / 2
    return np.pad(
        np.vstack((r, s, v[:, 22], w, np.zeros_like(w))),
        ((0, 0), (N // 2 - len(J) // 2,) * 2),
        mode="edge",
    )


def record(z):
    a = z[3:5]
    p = (a * a).sum(0)
    m = p.sum()
    require(not z[2:, [0, -1]].any() and not z[5:].any(), "halo and section")
    win = np.convolve(p, np.ones(17), mode="valid")
    peak = int(win.argmax())
    parts = {
        "best17": float(win[peak]),
        "best_center": int(X[peak + 8]),
        "field_peak": float(z[2].max()),
        "field_location": int(X[z[2].argmax()]),
    }
    for label, mask in [("left", X < -16), ("body", abs(X) <= 16), ("right", X > 16)]:
        parts[label] = float((p[mask] * X[mask]).sum() / m)
        parts[label + "_power"] = float(p[mask].sum())
    return dict(
        total=float(m),
        center=float((X * p).sum() / m),
        next_step=float((a[0] ** 2 - a[1] ** 2).sum() / m),
        outward_net=parts["right_power"] - parts["left_power"],
        **parts,
    )


def run(march, fn):
    results = []
    with np.load(OUT / "body_frames.npz", allow_pickle=False) as frames:
        for row in read("body_score"):
            key, name = row["id"], row["name"]
            if name not in (*ORIGINAL, "baseline"):
                continue
            w = frames[key + "_wave"]
            p = (w * w).sum(1)
            native = (p * J).sum(1) / p.sum(1)
            z = state(frames[key][0], w[0])
            y = flat(kick(views(z), N // 2, 1e-8))
            orig = delta(native, ORIGINAL[name]) if name in ORIGINAL else None
            free = z[3:5].copy()
            last = 0
            hist = {}
            err = 0.0
            for t in TIMES:
                if t > last:
                    march(z, 2 * (t - last))
                    march(y, 2 * (t - last))
                for _ in range(t - last):
                    x, b = np.roll(free[0], 1), np.roll(free[1], -1)
                    free = np.stack((0.6 * x - 0.8 * b, 0.8 * x + 0.6 * b))
                fp = (free * free).sum(0)
                q = record(z)
                q["free"] = float((fp * X).sum() / fp.sum())
                q["kicked"] = record(y)["center"]
                q["state_change"] = float(np.sqrt(((z - y) ** 2).sum()))
                require(abs(q["total"] - p[0].sum()) < 1e-10, "power")
                if t <= 80:
                    err = max(
                        err,
                        abs(q["center"] - native[t]),
                        abs(z[3:5, N // 2 - 208 : N // 2 + 208] - w[t]).max(),
                    )
                hist[t] = q
                last = t
            require(err < 1e-10, "native cross-check")
            scales = []
            for triple in TRIPLES:
                diff = {
                    k: delta({t: h[k] for t, h in hist.items()}, triple)
                    for k in ("center", "body", "left", "right", "kicked", "free")
                }
                require(
                    abs(diff["free"]) <= 1.25 + 1e-9
                    and abs(
                        diff["center"] - sum(diff[k] for k in ("body", "left", "right"))
                    )
                    < 1e-10,
                    "control",
                )
                scales.append(dict(times=triple, **diff))
            print(name, orig, err, [round(s["center"], 7) for s in scales], flush=True)
            results.append(
                {
                    "name": name,
                    "original": orig,
                    "error": err,
                    "trace": hist,
                    "scales": scales,
                }
            )
    require(len(results) == 4, "panel")
    write(
        "body_affine",
        {
            "rows": results,
            "definition": "middle minus linear interpolation",
            "kick": 1e-8,
        },
    )


if __name__ == "__main__":
    main(run)
