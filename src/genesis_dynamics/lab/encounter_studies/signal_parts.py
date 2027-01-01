"""Diagnostic hybrids at inherited h and radii. No new dynamics."""

import numpy as np

from .survivor_graft import N, main, parents, powers, require, trial, write


def combine(power, angle):
    w = power[3:5]
    d = angle[3:5]
    amp = np.hypot(*w)
    norm = np.hypot(*d)
    good = norm > 0
    out = w.copy()
    out[:, good] = d[:, good] / norm[good] * amp[good]
    missing = (~good) & (amp > 0)
    changed = np.max(abs((w * w).sum(0) - (out * out).sum(0)))
    require(changed < 1e-14, "site power")
    return out, {
        "zero_donor": int((~good).sum()),
        "fallback_sites": (np.flatnonzero(missing) - N // 2).tolist(),
        "fallback_power": float((amp[missing] ** 2).sum()),
        "tiny_donor_power": float((amp[norm < 1e-14] ** 2).sum()),
        "error": float(changed),
    }


def run(march, fn):
    rows = []
    for t in (6144, 1792):
        for side in (0, 24):
            z = parents(march, t, side)
            for a, b in ((0, 1), (1, 0)):
                q = z[1].copy()
                require(not q[5:].any(), "empty B")
                q[3:5], audit = combine(z[a], z[b])
                require(abs(powers(q) - powers(z[1])).max() < 1e-12, "class")
                key = f"{a}{b}"
                result = trial(march, fn, q, side, f"parts_{t}_{side}_{key}")
                print(
                    t,
                    side,
                    key,
                    result["peak"],
                    result["end"],
                    result["slip"],
                    audit["fallback_power"],
                    audit["tiny_donor_power"],
                    flush=True,
                )
                rows.append(dict(t=t, side=side, key=key, audit=audit, **result))
                write(
                    "signal_parts",
                    {
                        "order": "magnitude,orientation; 1 survivor, 0 sham",
                        "zero": "retain magnitude donor direction at zero orientation donor",
                        "rows": rows,
                    },
                )


if __name__ == "__main__":
    main(run)
