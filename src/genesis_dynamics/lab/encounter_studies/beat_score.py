"""Fixed-window harmonic comparison, not an inference of asymptotic waves."""

import numpy as np

from .audit import write
from .beat_causal import OUT, ROOT, labels, pinned, plan


def fit(data, angles, window):
    n = np.arange(*window)
    # Four harmonics on each branch. Physical wave, without block sign restoration.
    alpha = np.array([-sum(angles), angles[0] - angles[1]]) % (2 * np.pi)
    omega = (alpha[:, None] - 3 * np.pi) / 4 + np.arange(4) * np.pi / 2
    main = np.exp(1j * np.outer(n, omega.ravel()))
    clock = np.exp(1j * np.outer(n, [np.pi / 4, 3 * np.pi / 4]))
    basis = np.column_stack((main, clock, clock * ((n - n.mean()) / len(n))[:, None]))
    design = np.column_stack((basis.real, -basis.imag))
    weight = np.sqrt(np.hanning(len(n)))[:, None]
    y = data[n].reshape(len(n), 4)
    coef = np.linalg.lstsq(design * weight, y * weight, rcond=None)[0]
    z = (coef[:8] + 1j * coef[12:20]).reshape(2, 4, 2, 2)
    return z, omega, np.sqrt(np.mean(((design @ coef - y) * weight) ** 2, axis=0))


def score():
    trials = pinned(
        ROOT / "work/geodesic_correspondence/boundport/trial.json",
        "21c38ccadc26373b4f4c57fb2da2c1d0ef246994b9f51c5a55487c0d1057fb09",
    )
    theory = pinned(
        ROOT / "work/geodesic_correspondence/beatport/audit.json", plan["pins"][1]
    )
    speeds = pinned(
        ROOT / "work/geodesic_correspondence/beatspectrum/audit.json", plan["pins"][2]
    )
    runs = []
    with np.load(OUT / "beat_causal.npz") as ar:
        base = ar["blanklog"]
        bounds = np.array([ar[k] for k in ar.files if k.endswith("checks")])
        for i, label in enumerate(labels):
            f, s = ((0, 1), (2, 3), (0, 3))[i]
            angles = np.arccos(np.array([trials[f][1], trials[s][1]]) * 1e-9)
            for k, eps in enumerate(plan["eps"]):

                def get(name, i=i, k=k):
                    return np.array(
                        [
                            [ar[f"{i}_{k}_{rel}_{g}" + name] for g in (1, -1)]
                            for rel in (1, -1)
                        ]
                    )

                p = get("port")
                logs = get("log")
                y = (p[0].mean(0) - p[1].mean(0)) / (2 * eps**2)
                dual = (logs[:, :, :, :2] - base[:, :2]) / eps**2
                obs = {
                    "label": label,
                    "eps": eps,
                    "raw_peak": abs(y).max() * eps**2,
                    "linear_peak": abs(y).max() * eps,
                    "overall_sign": abs(p[:, 0] - p[:, 1]).max(),
                    "normalized_peak": abs(y).max(),
                    "dual_peak": abs(dual).max(axis=(0, 1, 2)).tolist(),
                    "dual_end": dual[:, 0, -1].tolist(),
                    "dual_delta": (dual[0, 0] - dual[1, 0])[31::32].tolist(),
                    "probe_leak_peak": logs[:, :, :, 2].max() / eps**2,
                    "probe_leak_end": logs[:, :, -1, 2].max() / eps**2,
                    "occupied_outside_peak": logs[:, :, :, 3].max(),
                    "power_err": abs(logs[:, :, :, 4] - eps**2).max(),
                    "occupied_power_err": abs(logs[:, :, :, 5] - base[:, 5]).max(),
                    "outside_h": logs[:, :, :, 6].max(),
                    "first_nonzero": [
                        int(idx[0])
                        if len(idx := np.flatnonzero((y[:, :, r] != 0).any(axis=1)))
                        else None
                        for r in range(2)
                    ],
                    "windows": [],
                }
                for window in plan["windows"]:
                    z, w, res = fit(y, angles, window)
                    results = []
                    if i < 2:
                        for side, l, lo, hi in theory[i]["outward_e6"]:
                            j = int(side > 0)
                            inner, outer = z[0, l, j]
                            v = abs(inner)
                            phase = np.sign(-np.sin(w[0, l])) * np.arccos(
                                np.cos(w[0, l]) / 0.6
                            )
                            ratio = outer / inner if v else np.nan
                            results.append(
                                {
                                    "side": side,
                                    "l": l,
                                    "inner": v,
                                    "outer": abs(outer),
                                    "inside": bool(lo <= v * 1e6 <= hi),
                                    "relative": v * 2e6 / (lo + hi) - 1,
                                    "modulus": abs(ratio),
                                    "phase_err": np.angle(ratio * np.exp(-16j * phase)),
                                    "inward_err": np.angle(ratio * np.exp(16j * phase)),
                                    "flight": 16
                                    * abs(np.sin(w[0, l]) / (0.6 * np.sin(phase))),
                                    "gap24": abs(z[1, l, j, 0]),
                                    "gap40": abs(z[1, l, j, 1]),
                                }
                            )
                    obs["windows"].append(
                        {
                            "window": window,
                            "results": results,
                            "residual": res.tolist(),
                            "amplitude": abs(z).tolist(),
                        }
                    )
                runs.append(obs)
        primary = [z for row in runs for z in row["windows"][-1]["results"]]
        summary = {
            "count": len(primary),
            "inside": sum(z["inside"] for z in primary),
            "within_ten": sum(abs(z["relative"]) <= 0.1 for z in primary),
            "outward_closer": sum(
                abs(z["phase_err"]) < abs(z["inward_err"]) for z in primary
            ),
            "gap_ratio_max": max(z["gap40"] / z["gap24"] for z in primary),
            "max_relative": max(abs(z["relative"]) for z in primary),
            "peak_ratios": [
                runs[k + 1]["raw_peak"] / runs[k]["raw_peak"] for k in (0, 2)
            ],
        }
        print(summary)
        write(
            "beat_causal",
            {
                "summary": summary,
                "plan": plan,
                "runs": runs,
                "worst_native": bounds[:, 0].max(),
                "guard": bounds[:, 1].min(),
                "multipliers": ar["lam"].tolist(),
                "baseline_growth": (base[-1, :2] - base[0, :2]).tolist(),
                "speed_table": speeds["rows"],
            },
        )
    for row in runs:
        print(
            row["label"],
            row["eps"],
            row["normalized_peak"],
            row["dual_peak"],
            row["probe_leak_peak"],
            row["first_nonzero"],
        )
        for w in row["windows"]:
            if r := w["results"]:
                print(
                    w["window"],
                    *[round(z["inner"], 7) for z in r],
                    round(max(abs(z["phase_err"]) for z in r), 5),
                    sum(z["inside"] for z in r),
                )


if __name__ == "__main__":
    score()
