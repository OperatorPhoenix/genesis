"""Exact packet checks for a conditional exclusion, not a classification by sampling.

Assume the two-wing local polynomial reduction and open single-emission
tests including all translates, global sign reversals and perturbed references.
Sign averaging cancels the additive terms. The trigger alone cancels
the pure background term. Rotation invariance of the isolated pair
then forces a radial additive function of squared length (no positivity
or regularity required). For homogeneous totals the remaining odd
additive map on quiet compact signals depends by translation only on
the vector sum in each bank. Two ticks rotate that sum by A. Since
A-I is onto, each map vanishes. None of this extends this conclusion
to arbitrary strong states, nonlocal totals or individual local readings.
"""

from fractions import Fraction as F

from .fabric_freeze import ROOT, pinned
from .rail_current import A, B, flow_pair, require, write

PIN = "c80f46fa866309bcee5bcdaa3e726a82d9389d9e68785ad6c030ae0e351f7cee"


def packet(m, s, x, y):
    # Jointly small even at maximum m. Zeros prevent wrap in the padded step.
    v = [[F(0)] * (2 * m + 6) for _ in range(2)]
    for i in range(m):
        for bank, value in zip(v, (x, y)):
            bank[2 * i + 2] = F(value * s**i, 2**20)
    l = v[0][-1:] + v[0][:-1]
    r = v[1][1:] + v[1][:1]
    step = [[a * u + b * w for u, w in zip(l, r)] for a, b in ((A, -B), (B, A))]
    (h, _), (p, _), power = flow_pair(v, step)
    n = sum(power)
    require(0 < n < F(1, 10**6) and n == sum(power[::2]), "single quiet class")
    return n, sum(h) / n, sum(p) / n


def run():
    spec = pinned(ROOT / "work/geodesic_correspondence/evencharge/audit.json", PIN)
    require((A - 1) ** 2 + B**2 == F(4, 5), "odd obstruction")
    rows = []
    for case in spec:
        m = case["length"]
        vals = [packet(m, s, x, y) for s in (-1, 1) for x, y in ((2, 1), (1, -2))]
        n, e, p = zip(*vals)
        require(len(set(n)) == 1, "budget")
        require(
            [(v, w) for _, v, w in vals]
            == [(F(q[3]), F(q[4])) for q in case["stencil"]],
            "independent current",
        )
        de = (max(e) - min(e)) / 2
        dp = (max(p) - min(p)) / 2
        require(
            de == F(case["min_error_E"]) == F(9, 50) * (1 - F(1, m))
            and dp == F(case["min_error_P"]) == A * (1 - F(1, 2 * m)),
            "half ranges",
        )
        rows.append(
            {
                "m": m,
                "total": str(n[0]),
                "energy": list(map(str, e)),
                "momentum": list(map(str, p)),
                "lower_E": str(de),
                "lower_P": str(dp),
            }
        )
    write(
        "charge_check",
        {
            "pin": PIN,
            "rows": rows,
            "scope": "quiet finite signals, homogeneous vacuum-subtracted finite-range invariant totals, two-wing and translated open flash hypotheses",
        },
    )


if __name__ == "__main__":
    run()
