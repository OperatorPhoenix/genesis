"""Moving-frame observations of zero and dim preparations. The laboratory update never shifts."""

import numpy as np

from ..runtime import require
from .units import OUT, A, build, run, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    logs = []
    for n in (48, 64, 112):
        _, st = build(n)
        for seed in (0, 1e-7, 3.9e-7, 4e-7, 1e-6):
            if n == 112 and seed:
                continue
            frames = []
            prev = None
            for t, u, err in run(st, n, [(0, 0, seed / A)], 128):
                q = np.roll(u, (-2 * t, -2 * t), axis=(0, 1))
                if t in (1, 2, 5, 8, 16, 32, 64, 96, 128):
                    a = abs(abs(q) - A)
                    y, x = np.indices(q.shape) - n // 2
                    rings = [
                        float(a[np.maximum(abs(x), abs(y)) == r].max())
                        for r in range(n // 2)
                    ]
                    frames.append(
                        {
                            "t": t,
                            "holes": int((q == 0).sum()),
                            "tip": float(q[n // 2, n // 2]),
                            "signs": int((q < 0).sum()),
                            "counts": [
                                int((abs(q - A) > eps).sum())
                                for eps in (0.01, 0.0001, 1e-8, 1e-12)
                            ],
                            "rings": rings,
                            "change": None
                            if prev is None
                            else float(abs(q - prev).max()),
                        }
                    )
                prev = q
            logs.append({"n": n, "seed": seed, "frames": frames})
            print(
                n,
                seed,
                frames[-1]["holes"],
                frames[-1]["signs"],
                frames[-1]["counts"],
                frames[-1]["change"],
                flush=True,
            )
    require(all(r["frames"][-1]["tip"] == 0 for r in logs if r["seed"] == 0), "hole")
    write("holes", logs)


if __name__ == "__main__":
    main()
