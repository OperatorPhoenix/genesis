"""Two charged reversals and third arrival, uniform reduced sections only."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import mpmath as mp
import numpy as np

from .rail_carrier import Scalar, contact, require, write

C = r"""
#define __USE_MINGW_ANSI_STDIO 1
#include <stdio.h>
#include <math.h>
#include <float.h>
typedef long double R;
int main(void){
    R f,v,x,y,l,m;
    if(LDBL_MANT_DIG<64) return 1;
    while(scanf("%Lf%Lf%Lf%Lf%Lf%Lf",&f,&v,&x,&y,&l,&m)==6){
        int n;
        for(n=0;n<10000000;n++){
            R p=x*x+y*y;
            if(fabsl(2*f+p/2)>=(6.L/55)*(1-p))break;
            R c=(1+4*f)/(1-p);
#ifdef ALT
            c=1+4*f+p*c;
            v=v+c*x*x+c*y*y;
#else
            v+=c*p;
#endif
            f+=v;
            R X=c*x-l,Y=c*y-m;
            l=x;m=y;x=X;y=Y;
        }
        printf("%d %.24Lg %.24Lg %.24Lg %.24Lg %.24Lg %.24Lg\n",n,f,v,x,y,l,m);
    }
    return 0;
}
"""


def fly(exe, states):
    lines = subprocess.run(
        [str(exe)],
        input="".join(
            " ".join(mp.nstr(z, 42) for z in state) + "\n" for state in states
        ),
        text=True,
        capture_output=True,
        check=True,
    ).stdout.splitlines()
    for line in lines:
        n, *coords = line.split()
        yield int(n), list(map(mp.mpf, coords))


def bounce(model, state):
    f, v, x, y, l, m = state
    s = ((0, f), (0, f - v), (0, mp.mpc(x, y)), (0, mp.mpc(l, m)))
    negative = False
    for _ in range(16):
        s, signals = contact(model, s)
        negative |= any(model.u + d < abs(c) for d, c in signals[:2])
    (_, f), (_, g), (_, z), (_, w) = s
    return (
        [f, f - g, z.real, z.imag, w.real, w.imag],
        float(max(abs(q[0]) for q in s)),
        bool(negative),
    )


def gain(t):
    if t < 0.443128316466:
        return 2.256421432031 - 4.092051992404 * t
    if t < 0.443150449457:
        return 1.097819947677 - 1.477456081236 * t
    return -1 + 3.256421432031 * t


def trial(exe, draws, depth):
    model = Scalar(mp.mpf)
    scales = [mp.mpf(int(i)) / 2**54 for i in draws]
    states = [[0, 0, r, 0, 0, r] for r in scales]
    rows = [
        {"draw": int(i), "r": float(r), "events": []}
        for i, r in zip(draws, scales, strict=True)
    ]
    for leg in range(depth):
        next_states = []
        for state_id, (n, state) in enumerate(fly(exe, states)):
            r = scales[state_id]
            f, v, x, y, l, m = state
            phase = (f - mp.sign(f) * model.A) / v
            e = {
                "steps": n,
                "sign": int(mp.sign(f)),
                "incoming": float(abs(v) / r),
                "charge": float((l * y - m * x) / r**2),
            }
            if leg < 2:
                s, tail, negative = bounce(model, state)
                next_states.append(s)
                e.update(
                    phase=float(phase),
                    law=gain(float(phase)),
                    gain=float(-s[1] / v),
                    outgoing=float(abs(s[1]) / r),
                    tail=tail,
                    negative=negative,
                )
            rows[state_id]["events"].append(e)
        states = next_states
    return rows


def main():
    mp.mp.dps = 60
    seed = 82419
    draws = np.random.default_rng(seed).integers(2**32, 2**33, 128)
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "flight.c"
        src.write_text(C, encoding="ascii")
        exe = src.with_suffix(".exe")

        def build(*flags):
            subprocess.run(
                ["gcc", "-O3", "-ffp-contract=off", *flags, str(src), "-o", str(exe)],
                check=True,
            )

        build()
        rows = trial(exe, draws, 3)
        build("-DALT")
        alt = trial(exe, draws, 2)
    a = 3 / 55

    def sine(f):
        return np.sqrt(1 - (0.5 + 2 * f) ** 2)

    barrier = 2 * (sine(-a) - sine(a)) / sine(0)
    for row, other in zip(rows, alt, strict=True):
        first, second, third = row["events"]
        row["phase_error"] = [
            abs(e["phase"] - q["phase"])
            for e, q in zip([first, second], other["events"], strict=True)
        ]
        row["step_match"] = all(
            e["steps"] == q["steps"]
            for e, q in zip([first, second], other["events"], strict=True)
        )
        require(
            first["sign"] == 1 and first["steps"] > 0 and second["steps"] > 0,
            "arrival orientation",
        )
        u2 = 2 * (1 - sine(a) / sine(0)) * first["law"] ** 2
        row["kernel_opposite"] = u2 > barrier
        row["kernel_speed"] = np.sqrt(
            barrier + second["law"] ** 2 * (u2 - barrier) if u2 > barrier else u2
        )
        row["kernel_error"] = (
            row["kernel_speed"] - (third if u2 > barrier else second)["incoming"]
        )
        row["opposite"] = second["sign"] == -1
        row["predicted_opposite"] = first["outgoing"] ** 2 > barrier
        row["transfer_errors"] = [
            b["incoming"] ** 2
            - e["outgoing"] ** 2
            + (e["sign"] - b["sign"]) * barrier / 2
            for e, b in [(first, second), (second, third)]
        ]
        if row["opposite"]:
            row["return_speed_error"] = third["incoming"] - np.sqrt(
                barrier + second["law"] ** 2 * max(0, first["outgoing"] ** 2 - barrier)
            )
        else:
            row["return_speed_error"] = second["incoming"] - first["outgoing"]
        row["resolved"] = (
            row["step_match"]
            and max(row["phase_error"]) < 0.005
            and all(e["steps"] < 10000000 for e in row["events"])
            and not first["negative"]
            and not second["negative"]
        )
    good = [row for row in rows if row["resolved"]]
    print(
        len(good),
        sum(r["step_match"] for r in rows),
        max(max(r["phase_error"]) for r in rows),
        sum(r["opposite"] for r in rows),
        sum(r["opposite"] != r["predicted_opposite"] for r in rows),
    )
    rng = np.random.default_rng(seed + 1)
    stats = {}
    for group in (good,):
        if not group:
            continue
        for name in ("phase", "gain"):
            x = np.array([[e[name] for e in r["events"][:2]] for r in group])
            z = x - x.mean(axis=0)
            z /= np.linalg.norm(z, axis=0)
            corr = z[:, 0] @ z[:, 1]
            shuffled = np.array(
                [z[:, 0] @ rng.permutation(z[:, 1]) for _ in range(10000)]
            )
            stats[name] = {
                "mean": x.mean(axis=0).tolist(),
                "corr": corr,
                "shuffled95": np.quantile(shuffled, [0.025, 0.975]).tolist(),
                "abs_at_least": int((abs(shuffled) >= abs(corr)).sum()),
            }
            print(name, stats[name])
        print(
            max(abs(r["return_speed_error"]) for r in group),
            max(abs(z) for r in group for z in r["transfer_errors"]),
        )
    write(
        "rail_chain",
        {
            "seed": seed,
            "barrier": barrier,
            "resolved_stats_10000_permutations": stats,
            "rows": rows,
            "scope": "Unconditioned dyadic draws r=draw/2^54. Long double interiors, 60-digit paired contacts, discard means after 16 steps. Third arrival speed only. Resolution screen checks two algebraically equivalent interior recurrences, step agreement, phase discrepancy below .005, no negatives, finite cap. No interval or independence claim.",
        },
    )


if __name__ == "__main__":
    main()
