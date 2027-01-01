"""Preserve the scored question independently of descriptive follow-up."""

import numpy as np


def dual(target, score, *, survivors, collective, exports, returns, unresolved):
    return {
        "original": {"target": target, "score": score},
        "observed": {
            "survivors": survivors,
            "collective": collective,
            "exports": exports,
            "returns": returns,
            "unresolved": unresolved,
        },
    }


def roller(row, histories):
    from ..clock_trials import locate
    from ..runtime import winding

    z = histories[-1]
    frame = z[-1]
    active = set(map(tuple, np.argwhere((frame != 0).any(2)).tolist()))
    groups = []
    while active:
        stack = [min(active)]
        active.remove(stack[0])
        part = []
        while stack:
            i, j = stack.pop()
            part.append((i, j))
            for pt in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1)):
                if pt in active:
                    active.remove(pt)
                    stack.append(pt)
        sub = np.zeros_like(frame)
        for pt in part:
            sub[pt] = frame[pt]
        obs = locate(sub)
        groups.append(
            {
                "sites": sorted(part),
                "state": [frame[p].tolist() for p in sorted(part)],
                "primary_winding": winding(obs[1]) if obs else None,
            }
        )
    same = np.flatnonzero(np.all(z == frame, axis=(1, 2, 3)))
    return dual(
        "first departure from sum of isolated states minus vacuum",
        {k: row[k] for k in ("first", "end", "last_tick", "peak_residual", "sites")},
        survivors=groups,
        collective={
            "peak_sites": max(row["sites"]),
            "end_sites": row["sites"][-1],
            "peak_difference": max(row["peak_residual"]),
            "end_difference": row["peak_residual"][-1],
        },
        exports=None,
        returns={"exact_endpoint_ticks": same.tolist()},
        unresolved=[
            "connected components include debris; identity and indefinite persistence unscored",
            "no calibrated export cuts",
        ],
    )
