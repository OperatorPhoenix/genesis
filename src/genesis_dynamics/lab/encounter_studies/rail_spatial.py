"""Periodic 4-cube. Reduced long-double approach and native five-tick contact."""

import json
import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

import numpy as np

from . import wavework as wave
from .audit import OUT
from .wavework import Reciprocal, U, contrast, put, require, write

C = r"""
#define __USE_MINGW_ANSI_STDIO 1
#include <stdio.h>
#include <math.h>
#include <float.h>
typedef long double real;
typedef struct { real x,y,f,a,b,v; } cell;
cell u[3][64];
void dump(cell *s){
    for(int i=0;i<64;i++){
        cell w=s[i];
        printf("%.23Lg %.23Lg %.23Lg %.23Lg %.23Lg %.23Lg\n",
               w.x,w.y,w.f,w.a,w.b,w.f-w.v);
    }
}
int main(void){
    if(LDBL_MANT_DIG<64)return 1;
    for(int i=0;i<64;i++){
        cell *w=u[0]+i;
        if(scanf("%Lf%Lf%Lf%Lf%Lf%Lf",&w->x,&w->y,&w->f,&w->a,&w->b,&w->v)!=6)return 2;
        w->v=w->f-w->v;
    }
    for(int n=0;n<250000;n++){
        cell *s=u[n%3],*next=u[(n+1)%3];
        int hits=0;
        for(int i=0;i<64;i++){
            cell w=s[i];
            real x=2*w.x,y=2*w.y,df=0;
            for(int h=1;h<=16;h*=4)for(int j=1;j<=3;j+=2){
                cell p=s[(i&~(3*h))|((i+j*h)&(3*h))];
                x+=p.x;y+=p.y;df+=p.f-w.f;
            }
            x/=16;y/=16;
            real b=w.x*x+w.y*y, N=2*w.f+df/8+b, t=N/(1-w.x*w.x-w.y*w.y);
            hits+=fabsl(t)>=6.L/55;
            real v=w.v+df/4+2*(b+t*(w.x*w.x+w.y*w.y));
            next[i]=(cell){2*(x+t*w.x)-w.a,2*(y+t*w.y)-w.b,w.f+v,w.x,w.y,v};
            if(fabsl(w.x)+fabsl(w.y)+fabsl(w.a)+fabsl(w.b)>.01L ||
               fabsl(w.f)>.06L || fabsl(w.f-w.v)>.06L)return 3;
        }
        if(hits){printf("%d %d\n",n,hits);dump(u[(n+2)%3]);dump(s);return 0;}
    }
    return 4;
}
"""
SH = (4, 4, 4)


def record(x, r):
    z = x.astype(np.longdouble)
    e = wave.energy(z)
    f, g = z[..., 2], z[..., 5]
    speed = (f - g).mean()
    return {
        "F": float(f.mean()),
        "G": float(g.mean()),
        "speed": float(speed),
        "speed_over_r": float(speed / r),
        "H": float(e["total"]),
        "Q": float(e["charge"]),
        "H_nonmean": float(
            e["total"] - wave.energy(z.mean((0, 1, 2), keepdims=True))["total"] * 64
        ),
        "Q_nonmean": float(
            e["charge"] - wave.energy(z.mean((0, 1, 2), keepdims=True))["charge"] * 64
        ),
        "spread": float(f.std()),
    }


def run(exe, g, step, target, noise):
    r = target["r"]
    initial = r * (noise + [1, 0, 0, 0, 1, 0])
    result = subprocess.run(
        [str(exe)],
        input=" ".join(map(str, initial.ravel().tolist())),
        text=True,
        capture_output=True,
        check=True,
    )
    header, body = result.stdout.split("\n", 1)
    n, hits = map(int, header.split())
    prev, hit = np.fromstring(body, sep=" ").reshape(2, *SH, 6)
    start = record(initial, r)
    pre = record(hit, r)
    phase = (pre["F"] - U / 2) / pre["speed"]
    require(
        abs(pre["H"] / start["H"] - 1) < 1e-7 and abs(pre["Q"] / start["Q"] - 1) < 1e-9,
        "approach balances",
    )
    raw = g.blank()
    put(raw, g.banks[0], prev)
    rows = []
    clips = []
    for k in range(5 * 17 + 1):
        j = k % 5
        index = g.banks[j]
        count = (6, 12, 9, 9, 10)[j]
        rails = raw[..., index : index + 2 * count].reshape(*SH, count, 2)
        if rails.min() <= 0:
            clips.append(
                {
                    "section": k // 5 - 1,
                    "stage": j,
                    "minimum": rails.min(),
                    "nonpositive": (rails <= 0).sum((0, 1, 2)).tolist(),
                    "zeros": int((rails == 0).sum()),
                }
            )
        if j == 0:
            x = contrast(raw, index, 6)
            if k == 5:
                error = abs(hit - x).max()
                require(error < 1e-13, "handoff")
            m = rails.mean(-1) - U
            row = record(x, r)
            row.update(
                section=k // 5 - 1,
                mean_excess=m.mean((0, 1, 2)).tolist(),
                max_abs_mean=abs(m).max(),
                gain=-row["speed"] / pre["speed"],
                loss=(1 - row["Q"] / start["Q"]) / pre["speed"],
                H_ratio=row["H"] / start["H"],
                Q_ratio=row["Q"] / start["Q"],
            )
            rows.append(row)
        if k < 85:
            raw = step.step(raw.ravel()).reshape(raw.shape)
    require(clips and clips[0]["section"] == 0, "first rail")
    last = rows[-1]
    print(
        target["n"],
        target["phase"],
        n,
        phase,
        hits,
        clips[0]["stage"],
        last["gain"],
        last["loss"],
        last["H_ratio"],
        last["Q_ratio"],
    )
    return {
        "nominal": target["n"],
        "target": target["phase"],
        "r": r,
        "initial": start,
        "incident": pre,
        "mean_phase": phase,
        "n": n,
        "T_hits": hits,
        "handoff_error": error,
        "clips": clips,
        "rows": rows,
    }


def main():
    seed = 82146
    noise = np.random.default_rng(seed).uniform(-1, 1, (*SH, 6))
    noise -= noise.mean((0, 1, 2))
    noise *= 0.005 / abs(noise).max()
    targets = json.loads((OUT / "rail_carrier.json").read_bytes())["rows"]
    with TemporaryDirectory() as tmp, patch.object(wave, "SH", SH):
        g = Reciprocal()
        step, graph = g.compile()
        src = Path(tmp) / "approach.c"
        src.write_text(C, encoding="ascii")
        exe = src.with_suffix(".exe")
        subprocess.run(
            ["gcc", "-O2", "-ffp-contract=off", str(src), "-o", str(exe)], check=True
        )
        cases = [
            run(exe, g, step, t, noise) for t in targets if t["n"] in (20000, 200000)
        ]
    write(
        "rail_spatial",
        {
            "graph": graph,
            "seed": seed,
            "noise": noise.tolist(),
            "cases": cases,
            "scope": "Shared centered noise. Reduced interior to section n-1 then 85 continuous native ticks through n+16. Clip sections relative to first N/T loss n. Nonmean balance is total minus homogeneous component. No long outgoing trajectory.",
        },
    )


if __name__ == "__main__":
    main()
