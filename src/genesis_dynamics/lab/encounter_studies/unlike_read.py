"""Read direct lineage currents, fixed-aperture returns and directional responses."""

import json

import numpy as np

from .unlike_pair import CUT, END, OUT, template


def read(key):
    return np.load(OUT / f"unlike_{key}.npy")


def lineage(a, i):
    z = a[:, 3:5].copy()
    z[1 - i :: 2] = a[1 - i :: 2, 5:]
    return z


def events(v):
    return np.flatnonzero(v).tolist()


def returns(d):
    lost = []
    regain = []
    away = False
    for t, a in enumerate(d):
        if not away and a > 0.10:
            lost.append(t)
            away = True
        elif away and a < 0.05:
            regain.append(t)
            away = False
    return {
        "lost": lost,
        "regained": regain,
        "end": float(d[-1]),
        "peak": float(d.max()),
    }


def sustained(loss):
    return returns(np.lib.stride_tricks.sliding_window_view(loss, 4).max(1))


def run():
    receipts = json.loads((OUT / "unlike_checks.json").read_text())
    metrics = np.load(OUT / "unlike_metrics.npz")
    results = {}
    histories = {}
    for name in receipts:
        if "both" not in name:
            continue
        d = int(name.split("_")[0])
        a = read(name)
        result = []
        for i, label in enumerate(("left", "right")):
            j0 = d * i
            solo = name.replace("both", label)
            b = read(solo)
            ref = np.stack([template(256, k, 0)[3][:, 120:137] for k in range(0, 8, 2)])
            loc = slice(j0 + 4, j0 + 21)

            def score(z, i=i, loc=loc, ref=ref, name=name):
                p = (lineage(z, i)[i::2, :, loc] ** 2).sum(1)
                return abs(p[:, None] - (ref**2).sum(1)).sum(2).min(1) / sum(
                    receipts[name]["stock"][i]
                )

            norm = sum(receipts[name]["stock"][i])

            def center(key, i=i, norm=norm):
                return metrics[key][:, i, 0] / norm

            diff = center(name) - center(solo)
            tick = np.arange(1 - i, END, 2)

            # Direct difference in x redistribution at each B -> A turn, before the next gather.
            def turn(z, tick=tick):
                return z[tick + 1, 3] ** 2 - z[tick, 5] ** 2

            price = abs(turn(a) - turn(b)).sum(1)

            # Evaluate the actual B on both field histories, holding B fixed.
            def redirected(h, a=a, tick=tick):
                x, y = a[tick, 5], a[tick, 6]
                return (((1 - h * h) * x + 2 * h * y) / (1 + h * h)) ** 2

            field_effect = redirected(a[tick, 2]) - redirected(b[tick, 2])
            require_close = abs(redirected(a[tick, 2]) - a[tick + 1, 3] ** 2).max()
            if require_close > 1e-12:
                raise ValueError("B return")
            cur = metrics[name][:, i, 4]
            prior = metrics[solo][:, i, 4]
            traces = {
                "native_B_tick": tick,
                "turn_diff": price,
                "pair_loss": score(a),
                "solo_loss": score(b),
                "centroid_diff": diff,
                "flux_diff": cur - prior,
            }
            if name == "18_0_1_both":
                traces["cut_loss"] = score(read(f"cut{i}"))
                traces["cut_shift"] = center(name)[CUT:] - center(f"cut{i}")
            traces["same_B_field_response"] = field_effect
            histories.update(
                {name + "_" + label + "_" + k: v for k, v in traces.items()}
            )
            result.append(
                {
                    "sustained": sustained(traces["pair_loss"]),
                    "solo_sustained": sustained(traces["solo_loss"]),
                    "direct_field_peak": abs(field_effect).sum(1).max(),
                    "direct_field_tick": int(tick[abs(field_effect).sum(1).argmax()]),
                    "center": center(name)[::512].tolist(),
                    "delta": diff[::512].tolist(),
                    "pair": returns(traces["pair_loss"]),
                    "solo": returns(traces["solo_loss"]),
                    "cut": returns(traces["cut_loss"])
                    if "cut_loss" in traces
                    else None,
                    "cut_end": traces["cut_shift"][-1]
                    if "cut_shift" in traces
                    else None,
                    "bridge_stock": (a[0, 3 + 2 * i : 5 + 2 * i, 18:25] ** 2).sum(),
                    "exterior_end": metrics[name][-1, i, 2:4].tolist(),
                    "cross_net": cur.sum(),
                    "cross_abs": abs(cur).sum(),
                    "turn_peak": price.max(),
                    "turn_peak_tick": int(tick[price.argmax()]),
                    "flux_peak_tick": int(abs(cur - prior).argmax()),
                    "first_turn_above_1e_8": next(
                        iter(tick[price > 1e-8].tolist()), None
                    ),
                }
            )
        sep = metrics[name][:, 1, 0] / sum(receipts[name]["stock"][1]) - metrics[name][
            :, 0, 0
        ] / sum(receipts[name]["stock"][0])
        results[name] = {
            "mean16": [sep[:16].mean(), sep[-16:].mean()],
            "sides": result,
            "min_sep": sep.min(),
            "max_sep": sep.max(),
            "reorder": events(np.diff(sep < 0)),
        }
    np.savez(OUT / "unlike_traces.npz", **histories)
    (OUT / "unlike_review.json").write_text(json.dumps(results, indent=2))
    return results


if __name__ == "__main__":
    run()
