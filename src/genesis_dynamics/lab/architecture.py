"""Compact clock discovery via forward enumeration of symmetry orbits.

No displacement, velocity, or requested next state enters the local update.
Signed channel alphabet {-a,0,a}, single amplitude. Screen uniform-gain
cubic images at integer precision before doing any floating-point rollout.
"""

from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

import numpy as np

from .kernel import law

SITES = ((0, 0), (0, 1), (1, 1), (1, 0))
HALO = ((0, 2), (1, 2), (0, -1), (1, -1), (-1, 0), (-1, 1), (2, 0), (2, 1))
COMPASS = np.array(
    [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)], dtype=int
)
REST = (0, 2, 4, 6)


def seeds():
    # All positive unit windings, modulo uniform quarter turns. Reflections give negative winding.
    for phase in range(2):
        for steps in product(range(-3, 4), repeat=4):
            if sum(steps) == 8:
                yield tuple((phase + sum(steps[:i])) % 8 for i in range(4))


@lru_cache(None)
def library(shell):
    """A monomial must span both axes of one unit square. Generate its full D4 orbit."""
    cy, cx = (0, 2) if shell else (0, 0)
    orbits = {}
    for triple in combinations_with_replacement(range(8), 3):
        term = tuple(
            (SITES[f // 2][0] - cy, SITES[f // 2][1] - cx, f % 2) for f in triple
        )
        if any(len({f[j] for f in term}) != 2 for j in (0, 1)):
            continue
        orbit = tuple(
            sorted(
                {
                    tuple(sorted((s * f[k], t * f[1 - k], f[2]) for f in term))
                    for k, s, t in product((0, 1), (-1, 1), (-1, 1))
                }
            )
        )
        orbits[orbit] = None
    return tuple(orbits)


def spec(rule, n=12, m=8):
    """Compile a discovered architecture into the ordinary audited ARCHĒ representation."""
    if not 7 <= n <= 128 or not 1 <= m <= 8:
        raise ValueError("Invalid shape or multiplicity")
    terms = []
    for shell, coeff in enumerate(rule):
        for code in coeff:
            if not 1 <= abs(code) <= len(library(shell)):
                raise ValueError("Invalid orbit")
            sign = 1 if code > 0 else -1
            for fs in library(shell)[abs(code) - 1]:
                offsets = tuple((y, x) for y, x, _ in fs)
                channels = tuple(c for _, _, c in fs)
                terms.append(law.StencilTerm(sign, m, offsets, 0, channels))
                # Internal C4 equivariance permits turning, standing still or extinction.
                terms.append(
                    law.StencilTerm(
                        sign * (-1) ** sum(channels),
                        m,
                        offsets,
                        1,
                        tuple(1 - c for c in channels),
                    )
                )
    return law.HomogeneousLatticeSpec(
        (n, n),
        tuple(terms),
        n_species=2,
        config=law.ArcheConfig.relaxed(n_species=2),
        name="compact clock search",
    )


def amplitude(m):
    a = 1.0
    for _ in range(256):
        b = 2 * m * a**3
        a = max(0.0, b / (16 / 11 + b) - 2**-20)
    return a


def patch(angles, n=12, a=0.88):
    z = np.zeros((n, n, 2))
    for (i, j), v in zip(SITES, COMPASS[list(angles)]):
        z[n // 2 - 1 + i, n // 2 - 1 + j] = v * a
    return z


@lru_cache(None)
def index_terms(shell):
    # Compile incidence once for all seeds. There are no other supported destinations
    # because the source bounding box has to coincide with the occupied square.
    out = []
    for o, orbit in enumerate(library(shell)):
        for dest, (i, j) in enumerate(HALO if shell else SITES):
            for fs in orbit:
                if all((i + y, j + x) in SITES for y, x, _ in fs):
                    out.append(
                        (
                            o,
                            dest,
                            [2 * SITES.index((i + y, j + x)) + sp for y, x, sp in fs],
                        )
                    )
    return tuple(out)


@lru_cache(None)
def evaluate(shell, angles):
    z = COMPASS[list(angles)]
    v = np.stack([z, z[:, [1, 0]] * [1, -1]]).reshape(2, 8)
    signal = np.zeros((len(library(shell)), len(HALO if shell else SITES), 2), np.int16)
    load = np.zeros_like(signal)
    for idx, dest, fs in index_terms(shell):
        value = v[:, fs].prod(1)
        signal[idx, dest] += value
        load[idx, dest] += abs(value)
    return signal.reshape(len(signal), -1), load.reshape(len(signal), -1)


def turn(before, after):
    for k in range(4):
        if np.array_equal(before, after):
            return k
        before = before[:, [1, 0]] * [-1, 1]
    return None


def fixed_banks():
    # Small interior D4 orbits and exterior orbits individually silent on the rest square.
    # Only two constructive contributions per active scalar. For m=8 this gives gain 16.
    banks = []
    for shell in (0, 1):
        r, _h = evaluate(shell, REST)
        ids = [
            i
            for i, g in enumerate(library(shell))
            if (not shell and len(g) == 4) or (shell and not r[i].any())
        ]
        limit = 4 if shell else 5
        for k in range(2, limit + 1):
            ix = np.array(list(combinations(ids, k)), dtype=np.int32)
            signs = np.array(list(product((-1, 1), repeat=k)), dtype=np.int16)
            if not shell:
                # Only nonempty, same magnitude, wound stationary supports survive.
                nz = abs(r).sum(1) > 0
                ix = ix[nz[ix].sum(1) == 2]
                pick, polarity = np.where((abs(signs @ r[ix]) == 2).sum(2) == 4)
                ix = ix[pick]
                sign = signs[polarity]
                val = (r[ix] * sign[:, :, None]).sum(1).reshape(-1, 4, 2)
                valid = np.array(
                    [turn(COMPASS[list(REST)] * 2, a) in (1, 3) for a in val],
                    dtype=bool,
                )
                ix, sign = ix[valid], sign[valid]
            else:
                sign = signs
            banks.append((shell, ix, sign))
    return banks


def images(bank, angles):
    """All discrete one-step images. Use even parity before enumerating signs."""
    shell, idx, polarity = bank
    signals, loads = evaluate(shell, angles)
    bits = (signals % 2) @ (1 << np.arange(signals.shape[1]))
    ok = np.bitwise_xor.reduce(bits[idx], axis=1) == 0
    ix = idx[ok]
    if shell:
        # A second 2x2 block that overlaps the first must have two exterior sites here.
        ix = ix[(loads[ix].sum(1) >= 2).sum(1) >= 2]
        pols = polarity

        def blocks():
            for start in range(0, len(ix), 1024):
                sub = ix[start : start + 1024]
                yield np.repeat(sub, len(pols), axis=0), np.tile(pols, (len(sub), 1))
    else:

        def blocks():
            yield ix, polarity[ok]

    for indices, sign in blocks():
        if not len(indices):
            continue
        v = (signals[indices] * sign[:, :, None]).sum(1)
        h = loads[indices].sum(1)
        good = ((v == 0) | ((abs(v) == 2) & (h == 2))).all(1)
        # An overlapping, nonstationary square confined to SITES + HALO has
        # two occupied sites in each bank. No direction is selected.
        cells = (v.reshape(len(v), -1, 2) != 0).any(2).sum(1)
        good &= cells == 2
        for row in np.flatnonzero(good):
            yield (
                tuple(map(int, v[row] // 2)),
                tuple(map(int, (indices[row] + 1) * sign[row])),
            )


def arrangement(a, b):
    coords = {
        p: tuple(x)
        for p, x in zip(SITES + HALO, zip((a + b)[::2], (a + b)[1::2]))
        if any(x)
    }
    if len(coords) != 4:
        return
    y, x = map(min, zip(*coords))
    block = [coords.get((y + i, x + j)) for i, j in SITES]
    if None not in block:
        return (y, x), np.array(block)


def discover():
    banks = fixed_banks()
    ids = [
        sum(len(g) == 4 for g in library(0)),
        sum(not x.any() for x in evaluate(1, REST)[0]),
    ]
    totals = [
        sum(comb(count, k) * 2**k for k in range(2, limit + 1))
        for count, limit in zip(ids, (5, 4))
    ]
    found = []
    count = 0
    cache = {}
    for angles in seeds():
        count += 1
        # Rotate a previously screened seed using D4 and C4 equivariance.
        # Remap each destination back before observing its displacement.
        if angles in cache:
            for rule in cache[angles]:
                a, b = (
                    tuple(v // 2 for row in part for v in row["signal"])
                    for part in (counts(rule, angles)[:4], counts(rule, angles)[4:])
                )
                delta, after = arrangement(a, b)
                found.append(
                    {
                        "angles": angles,
                        "rule": rule,
                        "offset": delta,
                        "turn": turn(COMPASS[list(angles)], after),
                    }
                )
            continue
        copies = []
        for k in range(1, 4):
            shifted = angles[k:] + angles[:k]
            equiv = tuple((v - 2 * (shifted[0] // 2)) % 8 for v in shifted)
            if equiv != angles:
                cache[equiv] = copies
        grouped = [{}, {}]
        for bank in banks:
            dst = grouped[bank[0]]
            for outcome, rule in images(bank, angles):
                # One sparse representative per output signature for each shell.
                dst.setdefault(outcome, rule)
        for a, ia in grouped[0].items():
            for b, ib in grouped[1].items():
                match = arrangement(a, b)
                if not match:
                    continue
                delta, after = match
                rotation = turn(COMPASS[list(angles)], after)
                if rotation not in (1, 3):
                    continue
                copies.append((ia, ib))
                found.append(
                    {
                        "angles": angles,
                        "rule": (ia, ib),
                        "offset": delta,
                        "turn": rotation,
                    }
                )
    found.sort(key=lambda r: (sum(map(len, r["rule"])), r["angles"], r["rule"]))
    return {"interior": totals[0], "exterior": totals[1], "seeds": count, "hits": found}


# First sparse representative of the positive quarter-turn family, in signed
# one-based orbit notation. This pin is only for reproducible world playback.
ROLLER = ((2, 19, -23, 24, -33), (-2, -8, 18, 46))
MOTION = (1, 4, 4, 7)
HEADINGS = ("Still", "East", "South", "West", "North")


def clock_spec(buffered=False, rule=ROLLER, n=12):
    raw = spec(rule, n)
    if not buffered:
        return raw
    # Same purely local cubic regeneration on each channel. This adds one
    # physical propagation stage, no externally switched phases.
    terms = [
        law.StencilTerm(t.sign, t.mult, t.offsets, t.dst_species + 2, t.src_species)
        for t in raw.terms
    ]
    for c in range(2):
        terms.append(law.StencilTerm(1, 8, ((0, 0),) * 3, c, (c + 2,) * 3))
    return law.HomogeneousLatticeSpec(
        (n, n),
        tuple(terms),
        n_species=4,
        config=law.ArcheConfig.relaxed(n_species=4),
        name="clock with cubic regeneration",
    )


def clock_seed(heading=1, charge=1, buffered=False, n=12):
    """Only initial state changes. No oscillator schedule is supplied to step()."""
    a = b = amplitude(8)
    if buffered:
        for _ in range(160):
            a, b = (
                8 * b**3 / (16 / 11 + 8 * b**3) - 2**-20,
                16 * a**3 / (16 / 11 + 16 * a**3) - 2**-20,
            )
    angles = MOTION if heading else REST
    z = patch(angles, n, a)
    if buffered:
        z = np.concatenate((z, patch(angles, n, b)), axis=-1)
    if heading:
        z = np.rot90(z, 1 - heading)
        # Choose the same global phase representative as seeds().
        for _ in range((-(angles[(1 - heading) % 4] // 2)) % 4):
            z = z.reshape(n, n, -1, 2)[..., [1, 0]].reshape(n, n, -1)
            z[:, :, ::2] *= -1
    if charge < 0:
        z = np.flip(z, axis=1 if heading in (2, 4) else 0)
    return z.copy()


def counts(rule, angles):
    """Full signed numerator and unsigned load coefficients per channel at unit amplitude."""
    rows = []
    for shell, codes in enumerate(rule):
        signals, loads = evaluate(shell, angles)
        inds = np.abs(codes) - 1
        sig = (signals[inds] * np.sign(codes)[:, None]).sum(0).reshape(-1, 2)
        den = loads[inds].sum(0).reshape(-1, 2)
        for p, a, b in zip(HALO if shell else SITES, sig, den):
            rows.append({"site": p, "signal": a.tolist(), "load": b.tolist()})
    return rows


def certificate(rule):
    s = spec(rule)
    return {
        "rule": rule,
        "terms": [
            {
                "target": t.dst_species,
                "m": t.mult,
                "sign": t.sign,
                "sources": [[*p, c] for p, c in zip(t.offsets, t.src_species)],
            }
            for t in s.terms
        ],
        "cases": [
            {
                "angles": angles,
                "vectors": COMPASS[list(angles)].tolist(),
                "rows": counts(rule, angles),
            }
            for angles in [REST, MOTION]
        ],
        "convention": "dy, dx, channel. Origin is top left. Divide signal and load by nothing. Multiply each by 8*a^3 before the ARCHĒ update. All other sites receive zero from this four-site input.",
    }
