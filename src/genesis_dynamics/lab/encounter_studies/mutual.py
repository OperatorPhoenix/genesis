"""Rotating two-channel lift of the 103992 two-update profile, with matched controls."""

import numpy as np

from ..kernel import law
from ..runtime import require
from ..worlds import audit
from .audit import write
from .screen import OUT


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    n = 256
    x = 120
    edges = []

    def add(k, w, *loc):
        edges.append(
            law.StencilTerm(
                int(np.sign(w)),
                abs(w),
                tuple((r,) for r in loc),
                k,
                (1 - k,) * len(loc),
            )
        )

    add(1, 1, 0)
    add(1, 7, 0, 0, 0)
    add(0, -5, 0, 0, 0)
    for r in (-1, 1):
        add(0, -1, r)
        add(0, 1, r, r, r)
        add(0, -4, 0, 0, r)
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(edges),
        n_species=2,
        config=law.ArcheConfig.relaxed(n_species=2),
        name="103992",
    )
    require(spec.is_reflection_symmetric(), "mirror")
    csr, st = audit(spec)

    def tick(z):
        return st.step(z.ravel()).reshape(z.shape)

    def seed(i, a):
        z = np.zeros((n, 2))
        z[i : i + 2, 0] = a
        z[:, 1] = tick(z)[:, 1]
        return z

    def run(z, t):
        h = [z]
        for _ in range(t):
            h.append(tick(h[-1]))
        h = np.array(h)
        require(not h[:, [0, -1]].any(), "seam")
        return h

    def sites(z):
        return (np.flatnonzero(abs(z[:, 0]) > 0.45) - x).tolist()

    a = seed(x, 0.8)
    b = seed(x + 6, -0.8)
    left = run(a, 1160)
    right = run(b, 400)
    both = run(a + b, 400)
    mirror = run((a + b)[::-1], 400)
    release = both[160].copy()
    release[x + 4 :] = 0
    later = run(release, 1000)
    ref = np.roll(left[160:], -1, axis=1)
    require(
        sites(left[400]) == [0, 1]
        and sites(right[400]) == [6, 7]
        and sites(both[400]) == [-1, 0, 7, 8],
        "shift",
    )
    require(
        abs(later[-1] - ref[-1]).max() < 1e-12
        and abs(both - mirror[:, ::-1]).max() < 1e-12,
        "release",
    )
    stats = []
    for h, site in [(left, x), (right, x + 7), (both, x), (both, x + 7), (later, x)]:
        u = h[:, site]
        det = u[:-1, 0] * u[1:, 1] - u[:-1, 1] * u[1:, 0]
        stats.append(
            [
                float((u * u).sum(1).min()),
                float(det.min()),
                float(det.max()),
                float(abs(u[:, 0]).min()),
            ]
        )
    require(all(q[1] > 0 and q[3] > 0.45 for q in stats), "rotation")
    print(stats)
    print(
        sites(left[400]),
        sites(right[400]),
        sites(both[400]),
        sites(later[-1]),
        abs(later[-1] - ref[-1]).max(),
        abs(both - mirror[:, ::-1]).max(),
    )
    extra = []
    for d in range(5, 13):
        for sign in [-1, 1]:
            h = run(a + seed(x + d, 0.8 * sign), 400)
            extra.append([d, sign, sites(h[-1])])
    print(extra)
    write(
        "mutual",
        {
            "csr": csr.csr_sha256,
            "stats": stats,
            "sweep": extra,
            "high": [sites(z) for z in both],
            "release_error": abs(later - ref).max((1, 2)).tolist(),
            "mirror": abs(both - mirror[:, ::-1]).max(),
        },
    )


if __name__ == "__main__":
    main()
