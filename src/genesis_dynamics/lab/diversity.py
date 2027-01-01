"""Open variation of homogeneous reflection pairs. Novelty uses behavior only."""

import numpy as np

from .encounters import trace
from .kernel import law
from .runtime import digest, require
from .worlds import audit


def generate(seed, count=64):
    rng = np.random.default_rng(seed)
    for i in range(count):
        # Each (sign,m,arity) bank is reflected around every receiver.
        yield (
            int(rng.choice([-1, 1])),
            int(rng.integers(1, 9)),
            int(rng.integers(1, 4)),
        )


def canonical(bank):
    return tuple(sorted(bank))


def build(bank, n=17):
    terms = []
    for s, m, k in bank:
        for side in (-1, 1):
            terms.append(law.StencilTerm(s, m, ((side,),) * k))
    spec = law.HomogeneousLatticeSpec((n,), tuple(terms))
    require(spec.is_reflection_symmetric(), "mirror")
    return audit(spec)


def observe(bank, seed, ticks=64):
    csr, st = build(bank)
    rng = np.random.default_rng(seed)
    z = rng.uniform(-1, 1, (17, 1))
    h = trace(st, z, ticks)
    period = next(
        (i for i in range(1, 9) if abs(h[-16:] - h[-16 - i : -i]).max() < 1e-7), None
    )
    return {
        "csr": csr.csr_sha256,
        "seed": seed,
        "active": int((abs(h[-1]) > 0.01).sum()),
        "period": period,
        "peak": abs(h[-1]).max(),
        "change": abs(h[-1] - h[-2]).sum(),
        "hash": digest(h),
    }


def explore(seed=391):
    population = []
    cells = {}
    seen = {}
    for term in generate(seed):
        parent = len(cells) % len(population) if population else None
        bank = [term]
        if parent is not None:
            for old in population[parent]["bank"]:
                if old[2] != term[2]:
                    bank.append(old)
        key = canonical(bank)
        row = {"bank": bank, "parent": parent}
        if key in seen:
            row["equivalent"] = seen[key]
        else:
            seen[key] = len(population)
            obs = observe(bank, seed)
            row["fit"] = obs
            tag = (obs["active"], obs["period"], int(obs["peak"] * 8))
            if tag not in cells:
                cells[tag] = len(population)
                row["held_out"] = observe(bank, seed + 1, 128)
        population.append(row)
    # Planted positive unary symmetric oscillator, determined by its actual recurrence.
    hits = []
    for term in [(s, m, k) for s in (-1, 1) for m in range(1, 9) for k in range(1, 4)]:
        _, st = build([term])
        h = trace(st, np.full((17, 1), 0.8), 64)
        if abs(h[-1]).min() > 0.8 and abs(h[-1] + h[-2]).max() < 1e-10:
            hits.append(term)
    require((-1, 8, 1) in hits, "missed planted inverter")
    return {
        "seed": seed,
        "population": population,
        "unique": len(seen),
        "cells": list(cells.values()),
        "directed": hits,
    }
