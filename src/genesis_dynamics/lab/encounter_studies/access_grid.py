"""All 128 two-site X3 pairs and fixed-seed background panels, no filtering."""

import numpy as np

from .access import OUT, advance, build, m, require, track, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 544
    x = n // 2
    csr, st = build(n)
    rows = []
    for k in range(256):
        if k & 8:
            continue
        a = m.seed(k, n, x)
        b = m.seed(k + 8, n, x)
        require(np.array_equal(np.argwhere(a != b), [[x, 3]]), "launch")
        r = track(st, b, 128)  # negative X3 first, as in the 111/103 trial
        rows.append(dict(mask=k, **r))
    print(
        "pairs",
        sum(r["ray_min"] > 0.5 for r in rows),
        max(r["reach"][2] for r in rows),
        flush=True,
    )
    n = 1696
    x = n // 2
    csr2, st = build(n)
    panels = []
    for kind in ("homogeneous", "fresh", "aged", "continuous"):
        for seed in range(16):
            rng = np.random.default_rng(55100 + seed)
            if kind == "homogeneous":
                a = np.tile(0.88 * (1 - 2 * ((seed >> np.arange(4)) % 2)), (n, 1))
            elif kind == "continuous":
                a = rng.uniform(-1, 1, (n, 4))
            else:
                a = rng.choice([-0.88, 0.88], (n, 4))
            if kind == "aged":
                for _ in range(192):
                    a = advance(st, a)
            observed = float(a[x, 3])
            a[x, 3] = -abs(observed)
            panels.append(
                dict(kind=kind, seed=seed, launch=observed, **track(st, a, 320))
            )
        sub = panels[-16:]
        print(
            kind,
            max(r["reach"][2] for r in sub),
            sum(r["last"][2] == 320 for r in sub),
            flush=True,
        )
    write(
        "access_grid",
        {
            "csr": csr.csr_sha256,
            "background": csr2.csr_sha256,
            "pairs": rows,
            "panels": panels,
        },
    )


if __name__ == "__main__":
    main()
