"""Native paired words on a ring. Compare every wave product sum before exchange."""

import numpy as np

from .fabric_freeze import ROOT, pinned
from .joint_turn import C, T, current, launch, require, rule, wave, write
from .sign_score import evolve

PIN = "85a5f911c981f86852ded6ed78f237bc0bf593f7e2c758b45462408b13f92818"


def mx(x):
    return float(np.max(np.abs(x)))


def orbit(x, y):
    j = np.arange(len(x))
    return min(mx(x - y[(s * j + k) % len(x)]) for k in j for s in (-1, 1))


def signals(frames):
    return np.stack(
        [wave(v[:, 8:16] if t % 2 else v[:, :8]) for t, v in enumerate(frames)]
    )


def run():
    spec = pinned(ROOT / "work/geodesic_correspondence/balancedread/audit.json", PIN)
    _, st = rule(24, "base")
    f = 16 * 0.14**2 * 0.01 / (float(C) + 32 * (1.2 * 0.14 - float(T)) ** 2) - float(T)
    require(abs(f - spec["f"]) < 1e-16, "angle")
    words = np.ones((2, 24), int)
    words[0, [0, 2, 8, 12]] = -1
    words[1, [0, 2, 6, 14]] = -1
    for w in words[:, ::2]:
        require(
            [w @ np.roll(w, k) for k in range(12)] == spec["corr"], "autocorrelation"
        )
    rows = []
    for case in spec["cases"]:
        angle = case["offset"] + np.arctan(f) + np.arctan(0.5)
        z = (
            0.1
            * words[:, None, :]
            * np.array([np.cos(angle), np.sin(angle)])[None, :, None]
        )
        frames = np.stack([evolve(st, launch(t)[1], 10) for t in z])
        a, b = map(signals, frames)
        require(mx(np.stack((a[1], b[1])) - z) < 1e-14, "B1")
        h = frames[:, :, :, 22]
        moments = np.array([[current(q)[:2] for q in w] for w in (a, b)], float)
        mat = np.stack([a[:8], b[:8]]).reshape(2, 16, 24)
        corr = np.fft.ifft(
            (np.fft.fft(mat)[:, :, None] * np.fft.fft(mat)[:, None, :].conj()), axis=-1
        ).real
        diff = mx(corr[0] - corr[1])
        p = (np.stack((a[10], b[10])) ** 2).sum(1)
        swapped = []
        for i in (0, 1):
            seed = frames[i, 7].copy()
            seed[::2, 22] = h[1 - i, 7, ::2]
            swapped.append((wave(evolve(st, seed, 3)[-1, :, :8]) ** 2).sum(0))
        swapped = np.array(swapped)
        observed = {
            "initial": moments[0, 0],
            "first_change": moments[0, 2] - moments[0, 0],
            "ep_split": (moments[0] - moments[1])[8:],
            "field_dist": orbit(*h[:, 7, ::2]),
            "read_dist": orbit(*p[:, 1::2]),
            "field_gap": mx(h[0, 7] - h[1, 7]),
            "reader_gap": mx(p[0, 1::2] - p[1, 1::2]),
            "h7": h[:, 7, ::2],
            "p10": p,
        }
        errors = {k: mx(np.asarray(v) - case[k]) for k, v in observed.items()}
        checks = {
            "cross": diff,
            "field_early": mx(h[0, :7] - h[1, :7]),
            "histogram": mx(np.diff(np.sort(h[:, 7]), axis=0)),
            "odd_field": mx(h[0, 7, 1::2] - h[1, 7, 1::2]),
            "odd_swap": mx(swapped[:, 1::2] - p[::-1, 1::2]),
            "even_hold": mx(swapped[:, ::2] - p[:, ::2]),
            "current_early": mx(moments[0, :8] - moments[1, :8]),
        }
        distances = {
            "full_ring": orbit(*h[:, 7]),
            "even_field": observed["field_dist"],
            "odd_reader": observed["read_dist"],
            "gap": observed["reader_gap"],
        }
        print(
            case["offset"],
            checks,
            distances,
            observed["first_change"],
            observed["ep_split"][0],
            max(errors.values()),
        )
        rows.append(
            {
                "offset": case["offset"],
                "checks": checks,
                "distances": distances,
                "errors": errors,
                "EP": moments.tolist(),
                "h7": h[:, 7].tolist(),
                "p10": p.tolist(),
                "swapped": swapped.tolist(),
            }
        )
    write("balanced_read", {"rows": rows, "pin": PIN})


if __name__ == "__main__":
    run()
