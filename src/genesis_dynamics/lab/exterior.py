"""Screen symmetric scalar source/return families. Select on isolated transport only."""

import json
from itertools import product

import numpy as np

from .architecture import clock_spec
from .clock_trials import locate
from .encounters import guard, place, save, trace
from .inventory import OUT
from .kernel import law
from .runtime import digest, require, winding
from .worlds import audit

DIRS = ((-1, 0), (1, 0), (0, -1), (0, 1))


def medium(n, source=1, power=3, spread=1, feedback=1, sign=0):
    terms = list(clock_spec(True, n=n).terms)
    for d in DIRS:
        if source:
            for c in range(2):
                terms.append(law.StencilTerm(1, source, (d, d), 4, (c, c)))
        if spread:
            terms.append(law.StencilTerm(1, spread, (d,) * power, 4, (4,) * power))
    if feedback:
        for c in range(2):
            ids = (4, 4, 4) if sign == 0 else (c + 2, 4, 4)
            terms.append(law.StencilTerm(sign, feedback, ((0, 0),) * 3, c, ids))
    spec = law.HomogeneousLatticeSpec(
        (n, n),
        tuple(terms),
        n_species=5,
        config=law.ArcheConfig.relaxed(n_species=5),
        name="exterior search",
    )
    require(spec.is_d4_isotropic(), "D4")
    return spec


def seed(n, y, q=1, k=0):
    return np.pad(place(n, True, (y, -6, 1), q, k), ((0, 0), (0, 0), (0, 1)))


def persistence(h, cutoff=0):
    initial, _ = locate(h[0])
    for i, z in enumerate(h):
        obs = locate(np.where(abs(z) > cutoff, z, 0))
        if (
            obs is None
            or winding(obs[1]) != 1
            or obs[0] != (initial[0], (initial[1] + i // 2) % len(z))
        ):
            return i
    return len(h)


def screen(n=16, ticks=96):
    rows = []
    for power, spread, sign in product((2, 3), (1, 2, 4), (-1, 0, 1)):
        params = {"power": power, "spread": spread, "sign": sign}
        spec = medium(n, **params)
        st = law.FastLatticeStepperF64(spec)
        h = trace(st, seed(n, -2), ticks)
        duration = persistence(h)
        mode = h[-1, ..., 4]
        rows.append(
            {
                "params": params,
                "duration": duration,
                "core_ticks": persistence(h, 0.001),
                "full_error": float(abs(h[-8:] - np.roll(h[-16:-8], 4, axis=2)).max()),
                "periodic_error": float(
                    abs(mode - np.roll(h[-3, ..., 4], 1, axis=1)).max()
                ),
                "exterior": float(mode[n // 2 - 4].max()),
                "density": float((mode != 0).mean()),
                "trace": digest(h),
            }
        )
    return rows


def compare(folder, params, name, n=36, ticks=32, delta=3, q=1, k=0):
    csr, st = audit(medium(n, **params))
    a = seed(n, -2)
    b = seed(n, -2 + delta, q, k)
    h = [trace(st, z, ticks) for z in (a, b, np.zeros_like(a), a + b)]
    require(all(guard(x) for x in h), "seam")
    require(not h[2].any(), "vacuum")
    residual = h[3] - (h[0] + h[1] - h[2])
    r = {
        "id": name,
        "params": params,
        "delta": delta,
        "q": q,
        "k": k,
        "n": n,
        "ticks": ticks,
        "csr": csr.csr_sha256,
        "hashes": list(map(digest, h)),
    }
    for label, idx in [("a", n // 2 - 2), ("b", n // 2 - 2 + delta)]:
        region = np.s_[:, idx : idx + 2, :, :2]
        err = np.max(abs(residual[region]), axis=(1, 2, 3))
        actual = h[3][region]
        control = h[0 if label == "a" else 1][region]
        r[label] = {
            "peak": err.tolist(),
            "support_equal": bool(np.array_equal(actual != 0, control != 0)),
        }
    r["field_residual"] = abs(residual[..., 4]).max((1, 2)).tolist()
    r["exterior"] = float(h[0][-1, n // 2 - 4, :, 4].max())
    r["duration"] = persistence(h[0])
    r["core_ticks"] = persistence(h[0], 0.001)
    r["joint_active_sites"] = (h[3][..., :2] != 0).any(-1).sum((1, 2)).tolist()
    save(folder, r, h)
    return r


def run():
    folder = OUT / "modes"
    folder.mkdir(exist_ok=True, parents=True)
    rows = screen()
    (folder / "screen.json").write_text(json.dumps(rows))
    eligible = [
        r
        for r in rows
        if r["core_ticks"] == 97
        and r["full_error"] < 1e-8
        and r["density"] < 0.5
        and r["exterior"] > 0
    ]
    require(eligible, "no localized traveling source")
    pick = max(eligible, key=lambda r: r["exterior"])
    print(pick, flush=True)
    p = pick["params"]
    results = []
    for name, opts in [
        ("coupled", {}),
        ("no_source", {"source": 0}),
        ("no_return", {"feedback": 0}),
        ("no_spread", {"spread": 0}),
    ]:
        results.append(compare(folder, {**p, **opts}, name))
        (folder / "rows.json").write_text(json.dumps(results))
    for d, q, k in [(4, 1, 0), (3, -1, 1)]:
        results.append(compare(folder, p, f"held_{d}", delta=d, q=q, k=k))
    (folder / "rows.json").write_text(json.dumps(results))


if __name__ == "__main__":
    run()
