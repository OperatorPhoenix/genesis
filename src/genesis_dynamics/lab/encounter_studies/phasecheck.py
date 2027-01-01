"""External held roster. Full launch for matched phases, local replay for all supplied rows."""

import json

import numpy as np

from ..kernel import ROOT
from ..runtime import digest, require
from .second import P as ORIGINAL
from .second import T, frames, signed

P = ORIGINAL + 160
from .audit import write
from .nextscan import CASES, N, X, history, m, seed, step
from .screen import OUT


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    ref = json.loads((ROOT / "work/geodesic_second/pairs.json").read_text())
    require(len({(r["mask"], r["gap"]) for r in ref}) == len(ref) == 136, "roster")

    def pad(z):
        return np.pad(z, ((160, 160), (0, 0)))

    _, st = m.compile_stencil(N + 320, m.stencil())
    _, local = m.build(512)
    worlds = [list(frames(st, pad(history(a, b)), T)) for a, b in CASES] + [
        list(frames(st, pad(seed(177, X + 1, 0.88)), T))
    ]
    amp = abs(worlds[-1][-1][P, 0])
    rows = []
    for r in ref:
        k, g = r["mask"], r["gap"]
        phase, start = r["initial"]
        c, i, *_ = m.META[phase]
        seq, dx, _ = m.DATA["cycles"][c]
        xx = start
        for t in range(T):
            require(xx - t >= 4, "approach")
            xx += dx[(i + t) % len(dx)]
        require(xx - T == 2 + g and seq[(i + T) % len(seq)] == k, "placement")
        full = k in (17, 238) and g == 1
        results = []
        for w, world in enumerate(worlds):
            z = np.zeros((512, 4))
            z[248:250] = world[-1][P : P + 2]
            z += np.sign(m.seed(k, 512, 250 + g)) * amp
            if full:
                partner = pad(seed(phase, X + 1 + start, 0.88))
                pair = world[0] + partner
                for t in range(T + 1):
                    require(np.array_equal(pair, world[t] + partner), "early")
                    if t < T:
                        pair = step(st, pair)
                        partner = step(st, partner)
                require(np.array_equal(pair[P - 248 : P + 264], z), "crop")
            signatures = []
            for t in range(231):
                if full:
                    require(
                        np.array_equal(pair[P - 248 : P + 264], z)
                        and not pair[[0, -1]].any(),
                        "match",
                    )
                if not z.any():
                    break
                require(not z[[0, -1]].any(), "seam")
                signatures.append(np.sign(z).astype(np.int8))
                if t < 230:
                    z = step(local, z)
                    if full:
                        pair = step(st, pair)
            if z.any():
                loc = np.flatnonzero(z.any(1))
                require(
                    len(loc) == 2 and loc[1] - loc[0] == 1 and abs(z[loc]).min() > 0.5,
                    "survival",
                )
                o = ["live", signed(z[loc]), int(loc[0]) - 248]
                q = r["outcomes"][w]
                require(
                    q[0] == "live" and q[1] == o[1] and q[2] * 230 + q[3] == o[2],
                    "live",
                )
            else:
                o = ["zero", t]
                require(o == r["outcomes"][w], "death")
            results.append([o, digest(np.array(signatures))])
        require(all(j == results[0] for j in results), "agreement")
        rows.append(
            {
                "k": k,
                "g": g,
                "full": full,
                "phase": phase,
                "start": start,
                "result": results[0],
            }
        )
    print(
        len(rows),
        sum(r["result"][0][0] == "live" for r in rows),
        [r for r in rows if r["full"]],
    )
    write("phasecheck", rows)


if __name__ == "__main__":
    main()
