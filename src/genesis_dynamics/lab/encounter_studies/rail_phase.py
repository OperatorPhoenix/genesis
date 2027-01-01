"""Unfitted phase sweep, long double reduced ideal carrier until F >= 3/55."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import mpmath as mp
import numpy as np

from .rail_carrier import coast, require, write

PROGRAM = r"""
#define __USE_MINGW_ANSI_STDIO 1
#include <stdio.h>
#include <float.h>
int main(void) {
    long double r;
    printf("%d\n",LDBL_MANT_DIG);
    while (scanf("%Lf",&r)==1) {
        long double x=r,y=0,a=0,b=r,F=0,v=0;
        int n=0;
        while(F<3.L/55 && n<4000000) {
            long double p=x*x+y*y,c=(1+4*F)/(1-p);
            long double X=c*x-a,Y=c*y-b;
            v+=c*p; F+=v;
            a=x;b=y;x=X;y=Y;n++;
        }
        printf("%d %.24Lg %.24Lg %.24Lg\n",n,(F-3.L/55)/v,v/r,(a*y-b*x)/(r*r));
    }
    return 0;
}
"""


def main():
    mp.mp.dps = 50
    s = mp.sqrt(3) / 2
    A = mp.mpf(3) / 55

    def integrand(x):
        t = mp.sqrt(1 - (mp.mpf(".5") + 2 * x * x) ** 2)
        return mp.sqrt((s + t) * s / (1 + 2 * x * x))

    T = mp.quad(integrand, [0, mp.sqrt(A)])
    seed = 82145
    X = np.random.default_rng(seed).uniform(1, 2, 64)
    cases = [(power, str(float(draw))) for power in (4, 5, 6, 7) for draw in X]
    launches = [mp.mpf(draw) / 10**power for power, draw in cases]
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "flight.c"
        exe = src.with_suffix(".exe")
        src.write_text(PROGRAM, encoding="ascii")
        subprocess.run(
            ["gcc", "-O2", "-ffp-contract=off", str(src), "-o", str(exe)], check=True
        )
        lines = subprocess.run(
            [str(exe)],
            input="".join(mp.nstr(r, 40) + "\n" for r in launches),
            capture_output=True,
            text=True,
            check=True,
        ).stdout.splitlines()
    bits = int(lines.pop(0))
    require(bits >= 64, "extended precision")
    rows = []
    for j, ((power, draw), r, line) in enumerate(
        zip(cases, launches, lines, strict=True)
    ):
        n, phase, speed, Q = line.split()
        n = int(n)
        phase = mp.mpf(phase)
        nominal = T / r - mp.mpf(".5")
        error = n - phase - nominal
        require(0 <= phase < 1 and n < 4000000, "first crossing")
        if j % 64 == 0:
            _, _, f, v = coast(float(r), 1j * float(r), 0.0, 0.0, n)
            print(line, r, (f - float(A)) / v)
            require(abs((f - float(A)) / v - float(phase)) < 1e-4, "binary64 spot")
        rows.append(
            {
                "power": power,
                "draw": draw,
                "n": n,
                "phase": float(phase),
                "speed": float(speed),
                "charge": float(Q),
                "error": float(error),
                "scaled": float(error / r),
                "predicted": int(mp.ceil(nominal)),
            }
        )
    for power in (4, 5, 6, 7):
        d = [u for u in rows if u["power"] == power]
        print(
            power,
            max(abs(u["error"]) for u in d),
            max(abs(u["scaled"]) for u in d),
            sum(u["predicted"] != u["n"] for u in d),
            np.histogram([u["phase"] for u in d], np.linspace(0, 1, 9))[0],
        )
    write(
        "rail_phase",
        {
            "scope": "Unfitted first geometric crossing of the ideal reduced recurrence. No clipping simulation, no phase distribution inferred. error=n-phase-(T/r-1/2), r=draw/10^power.",
            "T": str(T),
            "seed": seed,
            "bits": bits,
            "rows": rows,
        },
    )


if __name__ == "__main__":
    main()
