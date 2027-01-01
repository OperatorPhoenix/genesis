"""Signed local turns and readers as independent diagnostics of the 6144 launch."""

import numpy as np

from .late_export import isolate, main, replay, start, write
from .survivor_read import trace


def run(march, fn):
    base = start(march, 0, False)
    rows = []
    for side in (0, 24):
        solo = start(march, side, True)
        for mode in ("reset", "raw", "full"):
            cut = None if mode == "full" else 10
            q = isolate(base, side, cut, mode)
            readers = []
            if cut:
                sham = isolate(solo, side, cut, mode)
                for direction in ("L", "R"):
                    u = trace(q, side, direction)
                    v = trace(sham, side, direction)
                    readers.append(
                        {
                            "direction": direction,
                            "wave": float(np.linalg.norm(u - v) / np.linalg.norm(v)),
                            "tv": float(
                                abs((u * u - v * v).sum(0)).sum() / (2 * (v * v).sum())
                            ),
                        }
                    )
            record = replay(march, q, side, [1, -1])
            print(side, mode, record["logs"][-1]["gains"], readers, flush=True)
            rows.append(dict(side=side, mode=mode, readers=readers, **record))
            write("late_signed", {"rows": rows})


if __name__ == "__main__":
    main(run)
