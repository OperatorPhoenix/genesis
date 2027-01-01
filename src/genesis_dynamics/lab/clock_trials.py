"""Independent CSR replays for the forward architecture search."""

from collections import Counter
from itertools import product

import numpy as np

from .architecture import (
    COMPASS,
    HEADINGS,
    REST,
    ROLLER,
    amplitude,
    certificate,
    clock_seed,
    clock_spec,
    discover,
    patch,
    spec,
)
from .kernel import law
from .runtime import Universe, winding
from .worlds import audit


def locate(z):
    """Require exactly four active primary sites forming one plaquette, including across seams."""
    mask = (z[..., :2] != 0).any(2)
    if mask.sum() != 4:
        return
    corner = mask & ~np.roll(mask, 1, axis=0) & ~np.roll(mask, 1, axis=1)
    if corner.sum() != 1:
        return
    y, x = map(int, np.argwhere(corner)[0])
    v = z[
        [y, y, (y + 1) % len(z), (y + 1) % len(z)],
        [x, (x + 1) % len(z), (x + 1) % len(z), x],
        :2,
    ]
    if not (v != 0).any(1).all():
        return
    return (y, x), v


def verify(z, stepper, ticks, buffered=False):
    """Measure both invariants independently, with no skipping or post-step correction."""
    n = len(z)
    origin, v = locate(z)
    q = winding(v)
    if q not in (-1, 1):
        raise ValueError("No initial winding")
    old = np.array(origin)
    stride = 2 if buffered else 1
    offsets = set()
    phases = set()
    maxerr = 0.0
    for t in range(1, ticks + 1):
        prev = z
        z = stepper.step(prev.ravel()).reshape(prev.shape)
        obs = locate(z)
        if not obs or winding(obs[1]) != q:
            raise ValueError(f"Winding lost at {t}")
        pos, vec = obs
        shift = tuple(map(int, (np.array(pos) - old + n // 2) % n - n // 2))
        old = np.array(pos)
        # Odd ticks in the filtered variant update only the observed relay phase.
        quarter = np.stack((-v[:, 1], v[:, 0]), axis=1)
        if t % stride:
            if shift != (0, 0):
                raise ValueError("Partial shift")
            err = np.max(abs(vec - v))
        else:
            offsets.add(shift)
            sign = 1 if (quarter * vec).sum() > 0 else -1
            phases.add(sign)
            err = np.max(abs(vec - sign * quarter))
        maxerr = max(maxerr, float(err))
        v = vec
    if len(offsets) != 1 or len(phases) != 1 or maxerr > 1.0e-10:
        raise ValueError("Orbit check failed")
    return {
        "ticks": ticks,
        "q": q,
        "shift": list(offsets.pop()),
        "stride": stride,
        "quarter": phases.pop(),
        "max_error": maxerr,
    }


def replay_hits(rows):
    compiled = {}
    for r in rows:
        key = r["rule"]
        if key not in compiled:
            s = spec(key)
            if not s.is_d4_isotropic():
                raise ValueError("Biased stencil")
            csr, st = compiled[key] = audit(s)
            verify(patch(REST, a=amplitude(8)), st, 16)
        csr, st = compiled[key]
        trial = verify(patch(r["angles"], a=amplitude(8)), st, 32)
        if trial["shift"] != list(r["offset"]) or trial["quarter"] % 4 != r["turn"]:
            raise ValueError("Compressed search differs from ordinary CSR")
        r.update(trial=trial, csr=csr.csr_sha256)
    return len(compiled)


def search_report():
    out = discover()
    out["wiring_count"] = replay_hits(out["hits"])
    out["protocol"] = (
        "Forward search over D4-complete cubic interactions. Same stencil must keep a resting square. Relative displacement is measured after the update. One sparse representative per local image. Counts are separate banks, not rollout totals."
    )
    out["certificate"] = certificate(ROLLER)
    return out


def noise_trials(buffered, heading, eps, trials=24):
    u = Universe(world="buffered" if buffered else "roller", heading=heading)
    target = u.z.copy()
    u.advance(64, reduce=False)
    errors = []
    for seed in range(trials):
        z = target + np.random.default_rng(seed).uniform(-eps, eps, target.shape)
        for _ in range(64):
            z = u.stepper.step(z.ravel()).reshape(z.shape)
        errors.append(float(abs(z - u.z).max()))
    return {
        "buffered": buffered,
        "heading": heading,
        "epsilon": eps,
        "seeds": [0, trials - 1],
        "matched": sum(e < 1e-8 for e in errors),
        "trials": trials,
        "errors": errors,
    }


def census():
    # All compass patches modulo uniform quarter turns. No target velocity.
    csr, st = audit(clock_spec())
    a = amplitude(8)
    counts = Counter()
    survivors = []
    for tail in product(range(2), range(8), range(8), range(8)):
        z = patch(tail, a=a)
        initial_q = winding(COMPASS[list(tail)])
        zz = st.step(z.ravel()).reshape(z.shape)
        found = locate(zz)
        tag = "other"
        if found:
            pos, v = found
            # A pointwise quarter turn relative to the input array.
            zz0 = COMPASS[list(tail)][:, [1, 0]] * [-1, 1] * a
            if min(abs(v - zz0).max(), abs(v + zz0).max()) < 1e-12:
                tag = "rest" if pos == (5, 5) else "travel"
                survivors.append(
                    {
                        "angles": tail,
                        "mode": tag,
                        "q": initial_q,
                        "shift": [x - 5 for x in pos],
                    }
                )
        counts[f"{initial_q}/{tag}"] += 1
    return {
        "counts": dict(counts),
        "orbits": survivors,
        "csr": csr.csr_sha256,
        "scope": "1024 nonzero four-site compass seeds modulo global quarter turns. One-step relative quarter-turn test only. None means an antipodal edge.",
    }


def validate(ticks=256, trials=24):
    rows = []
    for buffered in (False, True):
        for n in (11, 12):
            s = clock_spec(buffered, n=n)
            if not s.is_d4_isotropic():
                raise ValueError("D4 failed")
            csr, st = audit(s)
            for h, q in product(range(5), (-1, 1)):
                z = clock_seed(h, q, buffered, n)
                ref = verify(z, st, ticks, buffered)
                exact = np.array(law.step_exact_fraction(csr, z.ravel()), float)
                fp32 = law.step_f32_csr(csr, z.ravel())
                rows.append(
                    dict(
                        buffered=buffered,
                        size=n,
                        seed=HEADINGS[h],
                        csr=csr.csr_sha256,
                        f64=float(abs(st.step(z.ravel()) - exact).max()),
                        f32=float(abs(fp32 - exact).max()),
                        **ref,
                    )
                )
    noise = [
        noise_trials(b, h, e, trials)
        for b, h in product((False, True), (0, 1))
        for e in (1.0e-8, 1.0e-7, 1.0e-6, 0.001, 0.01, 0.05, 0.10)
    ]
    ablations = []
    for h, c in product((0, 1), repeat=2):
        u = Universe(world="roller", heading=h)
        z = u.z.copy()
        z[:, :, c] = 0
        for t in range(1, 17):
            z = u.stepper.step(z.ravel()).reshape(z.shape)
            if not z.any():
                break
        ablations.append(
            {
                "seed": HEADINGS[h],
                "removed_initial_channel": c,
                "zero_at": t if not z.any() else None,
            }
        )
    return {
        "ablations": ablations,
        "orbits": rows,
        "noise": noise,
        "census": census(),
        "protocol": "Two sizes, two windings, five initial states per architecture. Every tick checked. Noise = independent uniform initial perturbation per scalar. Success = full state within 1e-8 of the unperturbed trajectory at tick 64.",
    }
