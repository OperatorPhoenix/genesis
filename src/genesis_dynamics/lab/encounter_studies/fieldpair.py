"""Physical-register replay with local amplitude interventions in the moving observation window."""

import json
from fractions import Fraction

import numpy as np

from ..kernel import ROOT
from ..runtime import require
from .units import OUT, A, build, write


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    source = json.loads((ROOT / "work/geodesic_fabric/field.json").read_text())
    tile = np.array([[float(Fraction(v)) for v in row] for row in source["X"]])
    n = 160
    mid = n // 2 + 16
    _, st = build(n)
    b = np.where((np.arange(n) - mid) % 8 < 4, 1, -1)
    vac = b[:, None] * b[None, :]

    def simulate(d, formed=False, cut=None):
        z = np.zeros((n, n, 4))
        z[:, :, 0] = A * vac
        for k in {0, d}:
            if formed:
                j = mid - k - np.arange(16)
                z[:, :, 0][np.ix_(j, j)] = tile * vac[np.ix_(j, j)]
            else:
                z[mid - k, mid - k, 0] = 0
        samples = []
        for t in range(21):
            if t:
                for _ in range(4):
                    z = st.step(z.ravel()).reshape(z.shape)
            u = z[:, :, 0] * vac
            require(
                max(abs(u[[0, -1]] - A).max(), abs(u[:, [0, -1]] - A).max()) < 1e-13,
                "seam",
            )
            if t == 6 and cut:
                for j in range(14, 19):
                    for i in range(14, 19):
                        if (i, j) == (18, 18):
                            continue
                        y, x = mid + 12 - j, mid + 12 - i
                        require(u[y, x] > 0, "sign")
                        value = A if cut == "vacuum" else single[6][j - 18, i - 18]
                        z[y, x, 0] = value * vac[y, x]
                require(np.array_equal(np.sign(u), np.sign(z[:, :, 0] * vac)), "edit")
            idx = (mid + 2 * t - np.arange(n)) % n
            samples.append((z[:, :, 0] * vac)[np.ix_(idx, idx)])
        return samples

    single = simulate(0)
    logs = []
    for d, formed, cut in [
        (16, False, None),
        (16, True, None),
        (18, False, None),
        (18, False, "vacuum"),
        (18, False, "isolated"),
        (20, False, None),
    ]:
        h = simulate(d, formed, cut)
        tip = [p[d, d] for p in h]
        first = next((i for i, v in enumerate(tip) if v), None)
        delta = h[-1][d, d + 1] - single[-1][0, 1]
        mixed = delta - (single[-1][d, d + 1] - A)
        side = 14 if cut else 16
        lead = max(
            abs(p[:side, :side] - q[:side, :side]).max() for p, q in zip(h, single)
        )
        if not formed:
            require(lead < 1e-13, "backward effect")
        if not cut and d in (16, 18):
            ref = next(
                r
                for r in source["cases"]
                if r["d"] == d and (r["mode"] == "formed") == formed
            )
            require(
                all(lo - 1e-9 <= tip[i] <= hi + 1e-9 for i, lo, hi in ref["tips"]),
                "tips",
            )
            require(
                (h[-1][d : d + 16, d : d + 16] < 0).sum() == len(ref["neg"]), "shape"
            )
        if d == 20:
            require(
                4.39e-8 < delta < 4.44e-8 and -1.05e-8 < mixed < -9.88e-9, "response"
            )
        print(d, formed, cut, first, tip[7], tip[-1], delta, mixed, flush=True)
        logs.append(
            {
                "d": d,
                "formed": formed,
                "cut": cut,
                "first": first,
                "tip": tip,
                "delta": delta,
                "mixed": mixed,
                "leader_error": lead,
                "leader_side": side,
            }
        )
    write("fieldpair", logs)


if __name__ == "__main__":
    main()
