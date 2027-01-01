"""Score immutable predictions against native continuous registers, with paired amplitudes."""

import numpy as np

from .fabric_freeze import coords, inputs, parts, pinned, theory
from .fabric_native import OUT, A, advance, frame, require, vacuum, write
from .plane import build


def scores(want, points):
    if "full" in want:
        return {"full": sorted(points) == list(map(tuple, want["full"]))}
    other = set(map(tuple, want.get("other", [])))
    check = {"other": other <= points} if other else {}
    if want["kind"] == "fan":
        rest = points - other
        xs = [x for x, y in rest]
        check.update(
            count=len(points) == want["count"],
            band=sorted({y for x, y in rest}) == want["band"],
            extremes=bool(xs) and [min(xs), max(xs)] == want["extremes"],
        )
    else:
        north = max((j for i, j in points), default=None)
        check.update(
            north=north == want["north"],
            xs=sorted(i for i, j in points if j == north) == want["xs"],
        )
    return check


def run():
    plan = pinned(
        OUT / "fabric_frozen.json",
        "ee6cc8bca0042d80b8ec3694c962b33575664ecdde8c99d0b9de695c39040fe0",
    )
    rows = []
    n = 144
    csr, st = build(n)
    for case, ref, want in zip(
        inputs()["cases"], plan["rows"], theory()["rows"], strict=True
    ):
        require(case["id"] == ref["id"] == want["id"], "id")
        a, b, c = parts(case)
        points = coords(a ^ b ^ c)
        ox, oy = [n // 2 - round((min(axis) + max(axis)) / 2) for axis in zip(*points)]
        require(
            all(48 <= i + ox < n - 48 and 48 <= j + oy < n - 48 for i, j in points),
            "cone",
        )
        vac = vacuum(np.arange(n) - ox, np.arange(n) - oy)
        init = vac.copy()
        for i, j in points:
            init[j + oy, i + ox] *= -1
        for noisy in (False, True):
            z = frame(
                init
                * (
                    A
                    + (
                        np.random.default_rng(case["amplitude_seed"]).uniform(
                            -0.0099, 0.0099, init.shape
                        )
                        if noisy
                        else 0
                    )
                )
            )
            misses = []
            first = None
            for t in range(25):
                y, x = np.where(z[:, :, 0] * vac < 0)
                sites = set(zip((x - ox).tolist(), (y - oy).tolist()))
                if sites != set(map(tuple, ref["sign"][t])):
                    misses.append([t, sorted(sites)])
                if first is None and sites != set(map(tuple, ref["isolates"][t])):
                    first = t
                if t < 24:
                    z = advance(st, z)
            err = float(abs(abs(z[:, :, 0]) - A).max())
            test = scores(want, sites)
            result = {
                "id": case["id"],
                "noisy": noisy,
                "kind": want["kind"],
                "first": first,
                "departure": first == want["first_departure"],
                "final": sorted(sites),
                "tests": test,
                "misses": misses,
                "err": err,
            }
            rows.append(result)
            print(
                case["id"],
                int(noisy),
                first,
                len(sites),
                result["departure"],
                test,
                len(misses),
                err,
                flush=True,
            )
    write("fabric_blind", {"csr": csr.csr_sha256, "rows": rows})


if __name__ == "__main__":
    run()
