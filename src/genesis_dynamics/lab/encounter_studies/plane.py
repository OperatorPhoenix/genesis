"""Four-channel native stroboscopic replay. Positive y points north."""

import json

import numpy as np

from ..kernel import ROOT, law
from ..runtime import require
from ..worlds import audit
from .audit import write
from .screen import OUT

N = 224
X, Y = 112, 56


def build(size=N):
    terms = []
    for a in (0, 2):
        terms.append(law.StencilTerm(1, 8, ((0, 0),), a + 1, (a,)))
        for k, loc in [
            (4, (0, 0, 0)),
            (2, (-1, -1, 0)),
            (2, (0, 1, 1)),
            (8, (-2, -1, 1)),
            (8, (-1, 1, 2)),
            (-8, (-2, 0, 2)),
        ]:
            terms.append(
                law.StencilTerm(
                    1 if k > 0 else -1,
                    abs(k),
                    tuple((i, 0) if a else (0, i) for i in loc),
                    (a + 2) % 4,
                    (a + 1,) * 3,
                )
            )
    spec = law.HomogeneousLatticeSpec(
        (size, size),
        tuple(terms),
        n_species=4,
        config=law.ArcheConfig.relaxed(n_species=4),
        name="xy fabric",
    )
    return audit(spec)


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    ref = json.loads((ROOT / "work/geodesic_fabric/steer.json").read_text())
    csr, st = build()
    print("built", flush=True)
    b = np.where(np.arange(N) % 8 < 4, 1, -1)
    vacuum = b[:, None] * b[None, :]
    frames = []
    for j in range(4):
        h = []
        z = np.zeros((N, N, 4))
        z[:, :, 0] = vacuum * (
            0.4434929834323936
            + np.random.default_rng(17).uniform(-0.0099, 0.0099, (N, N))
        )
        for x, y in ref["frames"][0]["worlds"][j]:
            z[y + Y, x + X, 0] *= -1
        for t in range(71):
            ys, xs = np.where(np.sign(z[:, :, 0]) != vacuum)
            require(
                min(xs.min(), ys.min(), N - 1 - xs.max(), N - 1 - ys.max()) >= 3, "seam"
            )
            h.append(set(zip((xs - X).tolist(), (ys - Y).tolist())))
            require(
                abs(abs(z[:, :, 0]) - 0.4434929834323936).max() < 0.01
                and not z[:, :, 1:].any(),
                "strobe",
            )
            if t < 70:
                for _ in range(4):
                    z = st.step(z.ravel()).reshape(z.shape)
        for f in ref["frames"]:
            require(h[f["t"]] == set(map(tuple, f["worlds"][j])), "reference")
        frames.append(h)
        print(j, len(h[-1]), flush=True)
    a, b, c, d = frames
    for t in range(71):
        free = {(x, y - 2 * t) for x, y in a[0] ^ b[0]}
        require(c[t] ^ d[t] == free and (a[t] ^ b[t] == free) == (t < 58), "contact")
        if t >= 60:
            tip = {
                (x + 2 * (t - 60), y - 2 * (t - 60))
                for x in (-32, -30)
                for y in (27, 29)
            }
            require(tip <= a[t] - b[t], "tip")
    write(
        "plane",
        {
            "csr": csr.csr_sha256,
            "worlds": [[sorted(z) for z in h] for h in frames],
            "residual": [len(p ^ q) for p, q in zip(a, b)],
        },
    )


if __name__ == "__main__":
    main()
