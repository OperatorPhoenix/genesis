"""Gaussian periodic five-cube, reduced first hit and native frozen-wave comparison."""

import subprocess
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from .wavework import SH, Reciprocal, U, average, contrast, put, require, section, write

C = r"""
#define __USE_MINGW_ANSI_STDIO 1
#include <stdio.h>
#include <math.h>
#include <float.h>
typedef long double real;
typedef struct {real x,y,f,l,m,v;} Site;
enum {L=5,M=L*L*L};
int nb[M][6];
Site field[3][M];
int main(void){
    if(LDBL_MANT_DIG<64)return 1;
    for(int i=0;i<M;i++){
        Site *w=field[0]+i;
        if(scanf("%Lf%Lf%Lf%Lf%Lf%Lf",&w->x,&w->y,&w->f,&w->l,&w->m,&w->v)!=6)return 2;
        w->v=w->f-w->v;
        for(int h=1,k=0;h<M;h*=L){
            int j=(i/h)%L;
            nb[i][k++]=i+(j==0?L-1:-1)*h;
            nb[i][k++]=i+(j==L-1?1-L:1)*h;
        }
    }
    for(int t=0;t<20000000;t++){
        Site *s=field[t%3],*next=field[(t+1)%3];
        int hits=0;
        for(int i=0;i<M;i++){
            Site w=s[i];
            if(!(fabsl(w.f)<.06L && fabsl(w.f-w.v)<.06L &&
               fabsl(w.x)+fabsl(w.y)+fabsl(w.l)+fabsl(w.m)<.01L))return 3;
            real x=2*w.x,y=2*w.y,df=0;
            for(int j=0;j<6;j++){
                Site p=s[nb[i][j]];
                x+=p.x;y+=p.y;df+=p.f-w.f;
            }
            x/=16;y/=16;
            real b=x*w.x+y*w.y, r2=w.x*w.x+w.y*w.y;
            real T=(2*w.f+df/8+b)/(1-r2);
            hits+=fabsl(T)>=6.L/55;
            real v=w.v+df/4+2*(b+T*r2);
            next[i]=(Site){2*(x+T*w.x)-w.l,2*(y+T*w.y)-w.m,w.f+v,w.x,w.y,v};
        }
        if(hits){
            printf("%d %d\n",t,hits);
            for(int j=t-1;j<=t;j++)for(int i=0;i<M;i++){
                Site w=field[j%3][i];
                printf("%.24Lg %.24Lg %.24Lg %.24Lg %.24Lg %.24Lg\n",w.x,w.y,w.f,w.l,w.m,w.f-w.v);
            }
            return 0;
        }
    }
    return 4;
}
"""


def approach(initial):
    with TemporaryDirectory() as tmp:
        src = Path(tmp) / "population.c"
        src.write_text(C, encoding="ascii")
        exe = src.with_suffix(".exe")
        subprocess.run(
            ["gcc", "-O3", "-ffp-contract=off", str(src), "-o", str(exe)], check=True
        )
        result = subprocess.run(
            [str(exe)],
            input=" ".join(map(str, initial.ravel().tolist())),
            capture_output=True,
            text=True,
            check=True,
        )
    header, body = result.stdout.split("\n", 1)
    n, hits = map(int, header.split())
    prev, hit = np.fromstring(body, sep=" ").reshape(2, *SH, 6)
    return n, hits, prev, hit


def wedge(x):
    return x[..., 2] * x[..., 1] - x[..., 3] * x[..., 0]


def main():
    seed = 82314
    r = 1e-7
    require(SH == (5, 5, 5), "side")
    initial = r * np.random.default_rng(seed).standard_normal((*SH, 6))
    n, hits, prev, hit = approach(initial)
    print(n, hits, flush=True)
    before = section(prev)
    err = abs(before[-1] - hit).max()
    require(
        err < 1e-14 and max(abs(x).max() for x in before) < U, "reduced predecessor"
    )
    stages = section(hit)
    nominal = [int((abs(x) >= U).sum()) for x in stages]
    require(nominal[3] == hits, "T count")
    sign = np.sign(hit[..., 2].mean())
    indices = [0, 1, 3, 4]
    launch = wedge(initial[..., indices] / r).sum()
    frozen = hit[..., indices] / r
    require(abs(wedge(frozen).sum() - launch) < 1e-8, "initial circulation")
    g = Reciprocal()
    step, graph = g.compile()
    raw = g.blank()
    put(raw, g.banks[0], hit)
    rows = []
    masks = []
    for t in range(11):
        x = contrast(raw, g.banks[0], 6)[..., indices] / r
        j = wedge(x)
        d = abs(j - wedge(frozen))
        row = {
            "t": t,
            "rms": np.sqrt(np.mean(np.sum((x - frozen) ** 2, axis=-1))),
            "Q": j.sum(),
            "Q_error": j.sum() - launch,
            "local_quantiles": np.quantile(d, [0.5, 0.9, 0.99, 1]).tolist(),
        }
        rows.append(row)
        print(row)
        if t == 10:
            break
        cur = frozen[..., :2]
        frozen = np.concatenate(
            [average(cur) + 2 * U * sign * cur - frozen[..., 2:], cur], axis=-1
        )
        counts = []
        for k in range(1, 6):
            raw = step.step(raw.ravel()).reshape(raw.shape)
            counts.append([int((raw == 0).sum()), int((raw < 0).sum())])
        masks.append(counts)
    require(sum(q[0] for q in masks[0]) > 0, "actual failure")
    write(
        "rail_population",
        {
            "seed": seed,
            "r": r,
            "graph": graph,
            "n": n,
            "hits": hits,
            "previous_error": err,
            "nominal": nominal,
            "sign": sign,
            "hit": hit.tolist(),
            "launch": launch,
            "rows": rows,
            "masks": masks,
            "scope": "One uncentered Gaussian launch. Long-double ideal approach, native 50 ticks from reconstructed first failure input. Q in units r squared. Local errors versus frozen carrier, median, 90%, 99%, maximum. Masks count zero and negative rails per tick.",
        },
    )


if __name__ == "__main__":
    main()
