"""Relaxed D1 lane 34. Independent binary64 row replay against archived grid and tracker."""

import ctypes as ct
import json
import subprocess
import sys
import tempfile
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

import numpy as np

from .fabric_freeze import ROOT
from .stock_filter import require

ARCH = ROOT / "work/geodesic_campaign_2026-12-29"
LANE = ARCH / "experiments/lane34_interaction"
OUT = ROOT / "work/geodesic_lab/natural/coast_d1.json"
FAMILY = "TrackC_D1_2sp_repulsive_AI"
C = r"""
#include <math.h>
#include <string.h>
#ifdef _WIN32
__declspec(dllexport)
#endif
int advance(double *z, int n, int steps){
 double a[260],b[260],x[260],y[260];
 for(int j=0;j<n;j++){a[j+2]=z[2*j];b[j+2]=z[2*j+1];}
 int t=0;
 for(;t<steps;t++){
  for(int k=0;k<2;k++){
   a[k]=a[n+k];b[k]=b[n+k];a[n+2+k]=a[2+k];b[n+2+k]=b[2+k];
  }
  for(int j=2;j<n+2;j++){
   double u=3*a[j]+2*a[j-1]+2*a[j+1]+24*(a[j]*a[j]);
   double v=a[j]+b[j]+2*b[j-1]+2*b[j+1]+b[j-2]+b[j+2];
   double r=(11./32*u)/(2.5+11./32*(u+16*b[j]))-0x1p-20;
   double s=(11./32*v)/(2.5+11./32*v)-0x1p-20;
   x[j]=r>0?r:0; y[j]=s>0?s:0;
  }
  if(!memcmp(x+2,a+2,n*sizeof(double)) && !memcmp(y+2,b+2,n*sizeof(double)))break;
  memcpy(a+2,x+2,n*sizeof(double));memcpy(b+2,y+2,n*sizeof(double));
 }
 for(int j=0;j<n;j++){z[2*j]=a[j+2];z[2*j+1]=b[j+2];}
 return t;
}
"""


def kernel(folder):
    lib = Path(folder) / "d1.dll"
    subprocess.run(
        [
            "gcc",
            "-O3",
            "-march=native",
            "-ffp-contract=off",
            "-shared",
            "-x",
            "c",
            "-",
            "-o",
            str(lib),
        ],
        input=C,
        text=True,
        check=True,
    )
    dll = ct.CDLL(str(lib))
    dll.advance.argtypes = [
        np.ctypeslib.ndpointer(np.float64, 2, flags="C_CONTIGUOUS,WRITEABLE"),
        ct.c_int,
        ct.c_int,
    ]
    return dll


def run(folder):
    sys.path.insert(0, str(ARCH))
    from .._reference import arche_engine as eng
    from .._reference import observables as obs

    sys.path.pop(0)
    term = eng.StencilTerm
    terms = [term(1, m, ((j,),), 0, (0,)) for j, m in [(0, 3), (-1, 2), (1, 2)]]
    terms += [
        term(1, 24, ((0,), (0,)), 0, (0, 0)),
        term(0, 16, ((0,),), 0, (1,)),
        term(1, 1, ((0,),), 1, (0,)),
    ]
    terms += [
        term(1, m, ((j,),), 1, (1,))
        for j, m in [(0, 1), (-1, 2), (1, 2), (-2, 1), (2, 1)]
    ]
    cfg = eng.ArcheConfig.relaxed(
        g_l=Fraction(5, 2),
        m_max=64,
        n_species=2,
        extra_notes=("dissipative_soliton_AI_unsaturated_inhibitor",),
    )
    spec = eng.HomogeneousLatticeSpec(
        (160,), tuple(terms), n_species=2, config=cfg, name=FAMILY
    )
    seed = np.zeros((160, 2))
    seed[78:83, 0] = 0.8
    base = eng.rollout(spec, seed, 600)[-1]
    dll = kernel(folder)
    check = seed.copy()
    dll.advance(check, 160, 600)
    graph = spec.compile()
    require(
        np.array_equal(check, base) and base[:, 0].argmax() == 80, "archived warmup"
    )
    sources = [
        ARCH / "harness" / (file + ".py") for file in ("arche_engine", "observables")
    ]
    sources += [
        LANE / f
        for f in (
            "run_lane34_suite.py",
            "pair_framework.py",
            "results_g2_g4.json",
            "LANE34_REPORT.md",
        )
    ]
    sources += [
        ARCH / "falsification" / f
        for f in ("audit_stage_b_lane34.py", "stage_b_lane34_audit.json")
    ]
    ledger = [
        json.loads(line)
        for line in (ARCH / "ledger/experiments.jsonl")
        .read_text(encoding="utf8")
        .splitlines()
        if "wake_kick_TrackC_D1" in line
    ]
    require(
        len(ledger) == 12 and all(d["csr_hash"] == graph.csr_sha256 for d in ledger),
        "both archived graph hashes",
    )
    archived = json.loads((LANE / "results_g2_g4.json").read_text(encoding="utf8"))[
        "block3_impulse_inertia"
    ]["wake_coasting_dissipative"][:6]
    result = {
        "scope": "Relaxed D1 only. Binary64 grid and independent positive autonomous row extension. Bit arrest or recurrence is not a real-arithmetic limit theorem.",
        "sources": {
            str(p.relative_to(ARCH)): sha256(p.read_bytes()).hexdigest()
            for p in sources
        },
        "csr": graph.csr_sha256,
        "config": cfg.to_dict(),
        "seed": "periodic 160, A[78:83]=.8 else zero, 600 steps. Only t0 additive u on A at +2,+3 and opposite at -2,-3, also absolute u in denominator. Never an edit to z0.",
        "rows": [],
        "ledger_runs": [d["run_id"] for d in ledger],
        "report": "Early ledger jump/coast at .1,.45 and late .8 mixed in prose. Same raw fields suffice for both tracker tables.",
    }

    def describe(z):
        n = len(z)
        c = n // 2
        a = z[:, 0]
        x = np.arange(n) - c
        ids = np.flatnonzero(a >= a.max() / 2)
        edges = []
        for j, s in [(ids[0], -1), (ids[-1], 1)]:
            edges.append(float(j - c + s * (a[j] - a.max() / 2) / (a[j] - a[j + s])))
        return {
            "center": [
                float(x @ col / col.sum()) if col.sum() else None for col in z.T
            ],
            "peak": int(a.argmax() - c),
            "edges": edges,
            "l1": z.sum(0).tolist(),
            "squares": (z * z).sum(0).tolist(),
            "nonzero": np.count_nonzero(z, axis=0).tolist(),
            "outside20": z[abs(x) > 20].sum(0).tolist(),
            "seam": np.max(z[[0, -1]], axis=0).tolist(),
        }

    def propagate(z, steps):
        require(
            z.shape == (160, 2) and z.min() >= 0 and z.max() <= 1,
            "positive periodic extension",
        )
        return dll.advance(z, 160, steps)

    def extend(z, t, control):
        z = z.copy()
        path = {t: describe(z)}
        lock = None
        for end in [500, 2000, 20000, 100000, 500000, 1000000, 2000000, 4000000]:
            if end <= t:
                continue
            n = propagate(z, end - t)
            if n < end - t:
                lock = t + n
                path[lock] = describe(z)
                break
            path[end] = describe(z)
            t = end
        # Look for short cycles without equating sub-ulp motion with exact stationarity.
        probe = z.copy()
        for period in range(1, 2049):
            propagate(probe, 1)
            if np.array_equal(probe, z):
                break
        else:
            period = None
        reference = eng.rollout(spec, z, period or 1, audit=False)[-1]
        require(
            period is not None and np.array_equal(reference, probe),
            "terminal grid check",
        )
        offset = round(describe(z)["center"][0])
        fit = (
            None
            if control is None
            else float(abs(z - np.roll(control, offset, axis=0)).max())
        )
        return {
            "path": path,
            "first_fixed": lock,
            "period": period,
            "integer_offset": offset,
            "translated_control_sup": fit,
            "terminal_sha": sha256(z.tobytes()).hexdigest(),
            "step_sup": float(abs(eng.rollout(spec, z, 1, audit=False)[1] - z).max()),
        }, z

    def spectrum(z):
        # Differentiate at strictly positive inputs and at strictly clipped output rows.
        # Columns of clipped coordinates do not affect the nonzero eigenvalues.
        coords = list(zip(*np.nonzero(z)))
        mat = np.zeros((320, 320))
        a, i = z.T
        for j, r in coords:
            if r == 0:
                w = 3 * a[j] + 2 * a[j - 1] + 2 * a[j + 1] + 24 * a[j] ** 2
                den = 80 / 11 + w + 16 * i[j]
                mat[2 * j, [2 * j - 2, 2 * j, 2 * j + 2]] = (
                    (80 / 11 + 16 * i[j]) * np.array([2, 3 + 48 * a[j], 2]) / den**2
                )
                mat[2 * j, 2 * j + 1] = -16 * w / den**2
            else:
                h = a[j] + i[j] + 2 * (i[j - 1] + i[j + 1]) + i[j - 2] + i[j + 2]
                mat[2 * j + 1, 2 * j] = 80 / 11 / (80 / 11 + h) ** 2
                mat[2 * j + 1, 2 * j - 3 : 2 * j + 6 : 2] = (
                    np.array([1, 2, 1, 2, 1]) * mat[2 * j + 1, 2 * j]
                )
        active = np.flatnonzero(z)
        roots = np.linalg.eigvals(mat[np.ix_(active, active)])
        return [
            [float(v.real), float(v.imag)]
            for v in sorted(roots, key=abs, reverse=True)[:4]
        ]

    def metrics(track):
        v = np.diff(track)[1:]
        half = np.flatnonzero(v <= 0.5 * v[0])
        active = np.flatnonzero(abs(v) > 0.01)
        return {
            "jump_t1": round(float(track[1]), 4),
            "coast_post_u0": round(float(track[-1] - track[1]), 4),
            "total_disp": round(float(track[-1]), 4),
            "v_half_ticks": int(half[0]) if half.size else 0,
            "active_coast_ticks": int(active[-1] + 1) if active.size else 0,
        }

    control = None
    result["base"] = describe(base)
    for idx, eps in enumerate([0, 0.1, 0.2, 0.3, 0.45, 0.6, 0.8]):
        u = np.zeros_like(base)
        u[82:84, 0] = eps
        u[77:79, 0] = -eps
        tr = eng.rollout(spec, base, 200, u0=u)
        a, i = base.T
        w = 3 * a + 2 * np.roll(a, 1) + 2 * np.roll(a, -1) + 24 * (a * a)
        h = (
            a
            + i
            + 2 * np.roll(i, 1)
            + 2 * np.roll(i, -1)
            + np.roll(i, 2)
            + np.roll(i, -2)
        )
        raw = (u + 11 / 32 * np.stack([w, h], axis=1)) / (
            2.5 + abs(u) + 11 / 32 * np.stack([w + 16 * i, h], axis=1)
        )
        z = np.maximum(raw - 2**-20, 0)
        require(raw.min() >= 0 and np.array_equal(z, tr[1]), "raw launch")
        for frame in tr[2:]:
            propagate(z, 1)
            require(np.array_equal(z, frame), "grid prefix")
        row, final = extend(z, 200, control)
        row.update(
            eps=eps, t1=describe(tr[1]), u_square=float((u * u).sum()), trackers={}
        )
        if idx == 0:
            control = final
            ctrl = {}
            result["site_roots_numeric"] = spectrum(control)
            result["base_vs_terminal"] = float(abs(base - final).max())
            result["terminal_profile_center_out"] = final[80:].tolist()
        for j, threshold in enumerate([0.05, 1e-6]):
            track = obs.track_single_structure_1d(
                tr, threshold=threshold, periodic=True, channel=0
            )["com"]
            if not idx:
                ctrl[j] = track
            dx = track - track[0] - (ctrl[j] - ctrl[j][0])
            m = metrics(dx)
            if idx:
                saved = ledger[6 * j + idx - 1]["summary_metrics"]
                require(
                    eps == saved["eps"] and all(m[k] == saved[k] for k in m),
                    "ledger tracker replay",
                )
                if j:
                    require(saved == archived[idx - 1], "final archive replay")
            row["trackers"][str(threshold)] = m
        result["rows"].append(row)
        print(
            eps,
            row["first_fixed"],
            row["period"],
            row["translated_control_sup"],
            flush=True,
        )
    # Extra controls are separated from the archived six.
    result["bond_seed"] = {}
    for delta in (0.0, -1e-5, 1e-5):
        z = np.zeros_like(seed)
        z[78:84, 0] = 0.8
        z[80, 0] -= delta
        z[81, 0] += delta
        row, bond = extend(z, 0, control)
        if not delta:
            result["bond_roots_numeric"] = spectrum(bond)
        result["bond_seed"][str(delta)] = row
        print(
            "bond",
            delta,
            row["first_fixed"],
            row["period"],
            row["path"][4000000 if row["first_fixed"] is None else row["first_fixed"]][
                "center"
            ],
        )
    result["bond_note"] = (
        "Separate six-site A=.8 seed [78..83] transfer delta from 80 to 81, no kick. Times since seed."
    )
    open_spec = eng.HomogeneousLatticeSpec(
        (256,),
        tuple(terms),
        boundary="open",
        n_species=2,
        config=cfg,
        name=FAMILY + "_open",
    )
    z = np.zeros((256, 2))
    z[126:131, 0] = 0.8
    start = eng.rollout(open_spec, z, 400)[-1]
    result["open_note"] = (
        "Separate stage B center ±2 asymmetric +.45/−.225, 400 warm, 150 ticks. Original edge test requires both signed edge advances >.5 and width recovery within .2."
    )
    result["open"] = []
    for sign in (1, -1):
        u = np.zeros_like(z)
        u[128 + 2 * sign, 0] = 0.45
        u[128 - 2 * sign, 0] = -0.225
        tr = eng.rollout(open_spec, start, 150, u0=u)
        pre, post, end = [describe(tr[j]) for j in (0, 1, 150)]
        delta = np.subtract(end["edges"], post["edges"])
        result["open"].append(
            {
                "sign": sign,
                "coast": end["center"][0] - post["center"][0],
                "edges": delta.tolist(),
                "peaks": [d["peak"] for d in (pre, post, end)],
                "bulk": bool(
                    min(sign * delta) > 0.5
                    and abs(np.diff(end["edges"])[0] - np.diff(pre["edges"])[0]) < 0.2
                ),
            }
        )
    if sys.platform == "win32":
        import _ctypes

        _ctypes.FreeLibrary(dll._handle)
    OUT.write_text(json.dumps(result, allow_nan=False) + "\n", encoding="utf8")
    print(result["open"], sha256(OUT.read_bytes()).hexdigest())


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        run(folder)
