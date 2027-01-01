"""Two simultaneous positive launches, isolated controls and delayed partner deletion."""

import numpy as np

from ..kernel import law
from ..runtime import require
from ..worlds import audit
from .audit import write
from .screen import OUT


def build(n, reverse):
    terms = []

    def add(k, w, *loc):
        terms.append(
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
    for r in [-1, 1] if not reverse else [1, -1]:
        add(0, -1, r)
        add(0, -1, r, r, r)
        add(0, -7, 0, 0, r)
        add(0, -4, 0, r, r)
        add(0, 2, 2 * r, 2 * r, 2 * r)
    add(0, 8, 0, -1, 1)
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(terms),
        n_species=2,
        config=law.ArcheConfig.relaxed(n_species=2),
        name="coast19",
    )
    require(spec.is_reflection_symmetric(), "mirror")
    return audit(spec)


def test(n, reverse):
    csr, st = build(n, reverse)

    def tick(z):
        return st.step(z.ravel()).reshape(z.shape)

    mid = n // 2
    solo = np.zeros((n, 2))
    solo[mid, 0] = 0.8
    solo[:, 1] = tick(solo)[:, 1]
    pair = np.roll(solo, -4, axis=0) + np.roll(solo, 4, axis=0)
    pairerr = []
    soloerr = []
    out = []
    anchors = []
    soloanchors = []
    ring = []
    mismatch = []
    gaps = []
    for t in range(2401):
        require(not pair[[0, -1]].any() and not solo[[0, -1]].any(), "seam")
        soloerr.append(float(abs(solo - np.roll(solo[::-1], 1, axis=0)).max()))
        left = pair[:mid]

        def center(q):
            w = (q * q).sum(1)
            return float(w @ np.arange(len(q)) / w.sum() - mid + 4) if w.any() else None

        pairerr.append(float(abs(pair - np.roll(pair[::-1], 1, axis=0)).max()))
        anchors.append(center(left))
        soloanchors.append(center(solo))
        if t == 800:
            cut = pair.copy()
            cut[mid:] = 0
        if t >= 800:
            sites = np.flatnonzero(pair.any(1))
            gaps.append(
                int(min(sites[sites > mid]) - max(sites[sites < mid]) - 1)
                if mid not in sites
                else -1
            )
            mismatch.append(float(abs(cut[:mid] - left).max()))
            require(not cut[mid:].any(), "crossing")
            if t >= 840:
                out.append(float(abs(left[0:-2] - ring[t % 40][2:]).max()))
            if t < 840:
                ring.append(left.copy())
            else:
                ring[t % 40] = left.copy()
            cut = tick(cut)
        if t < 2400:
            solo = tick(solo)
            pair = tick(pair)
    print(
        n,
        reverse,
        csr.csr_sha256[:10],
        anchors[800::400],
        soloanchors[800::400],
        max(soloerr),
        min(gaps),
        max(mismatch),
        max(out[-40:]),
        flush=True,
    )
    return {
        "n": n,
        "reverse": reverse,
        "csr": csr.csr_sha256,
        "anchors": anchors,
        "solo": soloanchors,
        "soloerr": soloerr,
        "pairerr": pairerr,
        "gaps": gaps,
        "cut": mismatch,
        "shift": out,
    }


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    rows = [test(n, r) for n, r in [(512, False), (512, True), (768, False)]]
    for r in rows:
        print(
            max(r["pairerr"]), next(i for i, q in enumerate(r["soloerr"]) if q > 1e-8)
        )
        require(
            max(r["cut"]) == 0
            and min(r["gaps"]) > 4
            and max(r["shift"][-40:]) < 1e-12
            and max(r["pairerr"]) < 1e-10,
            "free",
        )
    write("coast", rows)


if __name__ == "__main__":
    main()
