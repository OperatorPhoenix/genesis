"""Directed and diversity screens with no trajectory inputs to the law."""

import hashlib
import json
from functools import lru_cache
from itertools import pairwise, product

import numpy as np

from . import momentum as m
from .bench import STORE
from .kernel import HERE, law
from .receipt import atomic
from .runtime import digest, require
from .worlds import audit


def generate():
    for emit, spread, radius, sign in product((1, 2), (1, 2), (0, 2, 5, 8), (-1, 0, 1)):
        for delay in (0, 2, 4, 6):
            yield (emit, spread, radius, sign, 1, delay)


@lru_cache(12)
def medium(params, n):
    emit, spread, radius, sign, gain = params[:5]
    delay = params[5] if len(params) > 5 else 0
    require(
        2 * radius + 1 < n
        and sign in (-1, 0, 1)
        and all(0 <= v <= 8 for v in (emit, spread, gain)),
        "family",
    )
    terms = list(m.stencil())
    if emit:
        terms.append(law.StencilTerm(1, emit, ((0,),) * 2, 4 + delay, (0, 0)))
    for i in range(delay):
        terms.append(law.StencilTerm(1, 2, ((0,),), 4 + i, (5 + i,)))
    if spread:
        for side in (-1, 1):
            terms.append(law.StencilTerm(1, spread, ((side,),) * 3, 4, (4,) * 3))
    if gain:
        for k in range(4):
            for d in range(-radius, radius + 1):
                factors = (4, 4, 4) if not sign else (k, 4, 4)
                offsets = ((d,),) * 3 if not sign else ((0,), (d,), (d,))
                terms.append(law.StencilTerm(sign, gain, offsets, k, factors))
    spec = law.HomogeneousLatticeSpec(
        (n,),
        tuple(terms),
        n_species=5 + delay,
        config=law.ArcheConfig.relaxed(n_species=5 + delay),
        name="return",
    )
    require(spec.is_reflection_symmetric(), "orientation")
    return audit(spec)


def start(stim, n=39, x=17, mask=7):
    return np.pad(m.seed(mask, n, x, stim), ((0, 0), (0, 1)))


def run(params, z, ticks=64, noise=0, rng_seed=0):
    _, st = medium(tuple(params), len(z))
    rng = np.random.default_rng(rng_seed)
    z = np.pad(z, ((0, 0), (0, st.n // len(z) - z.shape[1])))
    frames = [z]
    for _ in range(ticks):
        if noise:
            z = z + noise * rng.uniform(-1, 1, z.shape)
        require(abs(z).max() <= 1, "range")
        z = st.step(z.ravel()).reshape(z.shape)
        frames.append(z)
    return np.array(frames)


def score(h):
    x = h[:, :, :4]
    field = h[:, :, 4]
    mask = x.any(2)
    outer = np.where(mask, 0, field)
    tags = [m.read(a) for a in x]
    tail = tags[-32:]
    locked = (
        all(tail)
        and len({r["cycle"] for r in tail}) == 1
        and all((b["x"] - a["x"] - a["j"]) % len(x[0]) == 0 for a, b in pairwise(tail))
    )
    return {
        "drift": tail[-1]["v"] if locked else None,
        "cycle": tail[-1]["cycle"] if locked else None,
        "outer": outer[-16:].max(),
        "field_peak": field.max(),
        "sites": int(mask[-1].sum()),
        "peak": abs(x[-1]).max(),
        "trace": digest(h),
        "shape": h.shape,
        "alive_ticks": int(mask.any(1).sum()),
    }


def screen(params):
    csr, _ = medium(params, 39)
    rows = [score(run(params, start(s))) for s in ("pulse", "negative", "none")]
    return {
        "params": params,
        "parent": "trial 19424",
        "csr": csr.csr_sha256,
        "trials": rows,
        "distinct": len({r["drift"] for r in rows if r["drift"] is not None}),
        "mobile_field": int(
            sum(r["drift"] not in ("0", None) and r["outer"] > 1e-5 for r in rows)
        ),
    }


def sweep(folder):
    folder.mkdir(exist_ok=True, parents=True)
    key = hashlib.sha256(
        b"".join(
            (HERE / f).read_bytes()
            for f in (
                "search.py",
                "momentum.py",
                "momentum.json",
                "kernel.sha256",
                "worlds.py",
            )
        )
    ).hexdigest()[:16]
    rows = []
    seen = {}
    diverse = {}
    for p in generate():
        path = folder / (key + "-" + "-".join(map(str, p)) + ".json")
        if path.exists():
            r = json.loads(path.read_text())
            require(
                tuple(r["params"]) == p and r["csr"] == medium(p, 39)[0].csr_sha256,
                "job identity",
            )
        else:
            r = screen(p)
            atomic(path, json.dumps(r, allow_nan=False))
        if r["csr"] in seen:
            continue
        seen[r["csr"]] = p
        descriptor = tuple(
            (a["sites"], a["cycle"], int(10 * a["peak"])) for a in r["trials"]
        )
        diverse.setdefault(descriptor, p)
        rows.append(r)
    chosen = max(
        rows,
        key=lambda a: (
            a["distinct"],
            a["mobile_field"],
            min(r["outer"] for r in a["trials"]),
        ),
    )
    return rows, chosen, list(diverse.values())


if __name__ == "__main__":
    rows, best, div = sweep(STORE / "search")
    print(len(rows), len(div), best, flush=True)
