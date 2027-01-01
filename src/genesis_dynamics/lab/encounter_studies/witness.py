"""Separated launch, free evolution, matching controls, and separately labelled interventions."""

from itertools import product

import numpy as np

from ..challenge import cut
from ..kernel import law
from ..runtime import require
from ..search import medium, score
from .audit import fate, track, write
from .follow import chains
from .screen import CHOSEN, OUT, glyphs, m, run, start
from .unequal import launch


def ends(x, t):
    return [(x + 4 - t, 27), (x + t - 1, 177)]


def paired(h, x):
    return all(list(glyphs(h[i])) == ends(x, i) for i in range(8, len(h)))


def witness():
    n, x, t = 481, 230, 208
    OUT.mkdir(parents=True, exist_ok=True)
    h = launch(89, 108, 5, 0.56, n, x, t)
    csr, _ = medium(CHOSEN, n)
    require(paired(h, x) and not h[:, :10].any() and not h[:, -10:].any(), "tails")
    a = start("none", n, x, 89)
    b = start("none", n, x + 5, 108) * (0.56 / m.AMP)
    controls = [run(CHOSEN, z, t) for z in (a, b, a * 0)]
    require([score(g)["drift"] for g in controls] == ["1/3", "-1/19", None], "control")
    delta = h - controls[0] - controls[1] + controls[2]
    first = int(np.flatnonzero(abs(delta).max((1, 2)) > 1e-12)[0])
    require(first == 3, "contact")
    logs = [track(h, 0, x, 89), track(h, 0, x + 5, 108)]
    for r in logs:
        require(r["first"]["strong"] == 2, "guard break")
    tails = []
    for j in range(2):
        t0 = next(
            i
            for i in range(3, 12)
            if all(ends(x, k)[j] in list(glyphs(h[k])) for k in range(i, 12))
        )
        tails.append(dict(begin=t0, **track(h, t0, *ends(x, t0)[j])))
    require(all("signs_kept" not in r["first"] for r in tails), "outgoing")
    paths = {}
    for f in (0, 0.1, 0.2, 0.5):
        roots = chains(h, f)
        paths[str(f)] = [sorted(roots.get(k, ())) for k, _ in ends(x, t)]
    require(
        paths["0"] == paths["0.2"] == [[x], [x + 5]] and paths["0.5"] == [[], []],
        "paths",
    )
    extra = []
    for i in range(8, t + 1):
        z = h[i, :, :4].copy()
        for j, _ in ends(x, i):
            z[j : j + 2] = 0
        extra.append(abs(z).max())
    require(extra[-1] == 0, "debris")
    # Exact rational evaluation on each sampled binary64 input, not a rational orbit.
    small = launch(89, 108, 5, 0.56, 65, 28, 10)
    err = []
    for i, z in enumerate(small[:-1]):
        q = law.step_exact_fraction(medium(CHOSEN, 65)[0], z.ravel())
        err.append(float(abs(np.asarray(q, float) - small[i + 1].ravel()).max()))
    require(
        max(err) < 2e-14
        and np.allclose(small, h[:11, x - 28 : x + 37], rtol=0, atol=2e-14),
        "oracle",
    )
    other = launch(89, 108, 5, 0.56, n + 40, x + 20, t)
    require(np.array_equal(h, other[:, 20:-20]), "domain")
    reflected = run(CHOSEN, h[0, ::-1].copy(), t)
    require(np.allclose(h, reflected[:, ::-1], atol=1e-11, rtol=0), "reflection")
    interventions = []
    for i, sites in [(3, [1, 2]), (3, [2, 3]), (3, [1, 3]), (4, [0, 1]), (4, [3, 4])]:
        for clear in (False, True):
            z = h[i].copy()
            z[:, :4] = 0
            if clear:
                z[:, 4:] = 0
            z[np.array(sites) + x, :4] = h[i, np.array(sites) + x, :4]
            g = run(CHOSEN, z, t - i)
            result = fate(g)
            expected = [] if i == 3 else [ends(x, t)[int(sites[0] == 3)]]
            require(
                result["tail"] == expected and (i == 4 or result["dead"] is not None),
                "isolation",
            )
            if i == 4:
                side = int(sites[0] == 3)
                require(
                    all(
                        list(glyphs(g[k - i])) == [ends(x, k)[side]]
                        for k in range(16, t + 1)
                    ),
                    "autonomous tail",
                )
            interventions.append(
                dict(t=i, relative_sites=sites, clear_aux=clear, **result)
            )
    no_return = launch(89, 108, 5, 0.56, n, x, t, cut(CHOSEN, 4))
    require(paired(no_return, x), "no return")
    variants = []
    for l, r in product([89, 166], [108, 147]):
        g = launch(l, r, 5, 0.56, 161, 75, 56)
        variants.append(dict(l=l, r=r, **fate(g)))
    sweep = []
    for k in range(420, 891, 5):
        g = launch(89, 108, 5, k / 1000, 161, 75, 56)
        sweep.append([k, list(glyphs(g[-1])), int(g[-1, :, :4].any(1).sum())])
    # Independent input amplitude tags. Both sides can carry traces of both inputs.
    tags = []
    for u, w in product([0.87, 0.89], [0.558, 0.562]):
        g = run(CHOSEN, a * (u / m.AMP) + b * (w / 0.56), t)
        require(paired(g, x), "tag")
        tags.append(
            [
                u,
                w,
                [
                    [i, abs(g[i, x + 4 - i, 0]), abs(g[i, x + i, 0])]
                    for i in (12, 24, 100, 208)
                ],
            ]
        )
    require(sum([s for _, s in b] == [27, 177] for _, b, _ in sweep) == 45, "sweep")
    result = dict(
        mirror_error=abs(h - reflected[:, ::-1]).max(),
        params=CHOSEN,
        n=n,
        x=x,
        t=t,
        csr=csr.csr_sha256,
        controls=[score(g) for g in controls],
        first=first,
        incoming=logs,
        outgoing=tails,
        paths=paths,
        extra=extra,
        oracle=err,
        isolation=interventions,
        no_return=fate(no_return),
        polarity=variants,
        sweep=sweep,
        tags=tags,
        **fate(h),
    )
    write("witness", result)
    np.savez_compressed(
        OUT / "frames.npz",
        joint=h,
        left=controls[0],
        right=controls[1],
        no_return=no_return,
    )
    print(
        result["tail"],
        8 + max(i for i, q in enumerate(extra) if q) + 1,
        tails[0]["begin"],
        tails[1]["begin"],
    )


if __name__ == "__main__":
    witness()
