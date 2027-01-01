"""Fixed autonomous media. Builders set initial conditions, never update particles."""

import json
from functools import lru_cache
from itertools import combinations

import numpy as np

from . import polarization as pol
from .architecture import clock_seed, clock_spec
from .kernel import HERE, PIN, law

RECIPES = json.loads((HERE / "recipes.json").read_text())
if RECIPES["pin"] != PIN:
    raise RuntimeError("Recipe version mismatch")

CARRIERS = ("carrier", "detuned")
WORLDS = {
    "return": (
        "Drift and field",
        "E14 · 7 channels",
        "A delayed scalar field feeds back through symmetric shunts over ±8 sites. Compare Variable drift with identical preparations.",
        "momentum",
    ),
    "momentum": (
        "Variable drift",
        "Trial 19424 · 4 channels",
        "Same rest core, with two flanking patterns swapped or absent. Current is a single step. Drift averages a recurrent cycle. Explore six-step prediction in E06.",
        "momentum",
    ),
    "carrier": (
        "Mobile memory",
        "Quadrature · 6 channels",
        "Two sites transport an internal record. Change the pulse or try independent ignition. No spatial winding.",
        "transport",
    ),
    "detuned": (
        "Detuned pair",
        "Retention knockout",
        "Reduced multiplicity tests transport after the stored imbalance fades. Compare against Mobile memory.",
        "transport",
    ),
    "breather": (
        "Breather",
        "Retention · 21 channels",
        "An outer pulse leaves a signed record. The hub breathes every four ticks. The three occupied sites stay fixed.",
        "breather",
    ),
    "insulated": (
        "Insulated",
        "No pulse coupling",
        "Same breather with the outer connection removed. Compare polarization after a pulse.",
        "breather",
    ),
    "weakened": (
        "Weakened",
        "Memory ablation",
        "One arm coupling per side drops from 8 to 7. Try an initial imbalance and compare memory after 1,024 ticks.",
        "leakage",
    ),
    "roller": (
        "Rolling square",
        "Discovered · 2 channels",
        "Change the seed to switch rest and travel on the same wiring. Quarter-turn per tick. Sensitive to noise.",
        "rolling",
    ),
    "buffered": (
        "Buffered square",
        "Cubic relay · 4 channels",
        "A local cubic stage filters weak errors. Two synchronized initial layers, one move per two ticks. Observe the primary plane.",
        "rolling",
    ),
    "wave": (
        "Interference cell",
        "Arc IV-B",
        "Two adjacent phase vectors select a direction. Reverse the phase on unchanged wiring.",
        "interference",
    ),
    "collision": (
        "Collision chamber",
        "Arc IV-B",
        "Two incoming cells. Vary their relative phase to change the collision.",
        "interference",
    ),
    "square": (
        "Circulating square",
        "Working candidate",
        "An unwound patch on the plane. Inspect its phase after two ticks. Silent sites cannot be recruited.",
        "square",
    ),
    "glider": (
        "Planar glider",
        "G1_B4",
        "A four-site seed on a symmetric plane. The second channel is refractory activity, not a phase.",
        "gliders",
    ),
    "well": (
        "Attraction well",
        "G2_M1",
        "Two bond-centered cores in an active background. Count cores on A only. Inspect the mediator separately.",
        "attraction",
    ),
    "hot": (
        "Hot start",
        "Arc IV-B substrate",
        "Random signed activity on the interference ring. Compare multiplicities and seeds.",
        "cooling",
    ),
    "spark": (
        "Local ignition",
        "Arc IV-B substrate",
        "Four random neighboring sites. Follow extinction, propagation or fragmentation.",
        "interference",
    ),
    "empty": (
        "Silent ring",
        "Arc IV-B substrate",
        "No external input. Edit two adjacent sites or plant a wave.",
        "interference",
    ),
    "graph": (
        "Relational network",
        "Graph control",
        "Random directed hypergraph with unary and pair inputs. Circular layout is display only. No spatial distance enters the law.",
        "geometry",
    ),
}
RINGS = {"wave", "collision", "hot", "spark", "empty"}


@lru_cache(maxsize=24)
def compile_world(key, mult=3, seed=42):
    if key == "return":
        from .challenge import CHOSEN, medium

        return medium(CHOSEN, 39)
    if key == "momentum":
        from .momentum import build

        return build()
    if key in CARRIERS:
        from .carrier import build

        return build(key)
    if key in pol.NAMES:
        return pol.build(key)
    if key in ("roller", "buffered"):
        return audit(clock_spec(key == "buffered"))
    graph = key == "graph"
    if graph:
        rng = np.random.default_rng(seed)
        rows = []
        for i in range(36):
            a, b, c, d = map(int, rng.choice(36, 4, replace=False))
            rows.append([(1, 2, (a,)), (-1, 2, (b,)), (1, 6, (c, d))])
        spec = law.GeneralHypergraphSpec.from_incoming(36, rows)
    else:
        if key == "square":
            dirs = [(-1, 0), (0, 1), (1, 0), (0, -1)]
            terms = [law.StencilTerm(1, 8, ((0, 0),), 1, (0,))]
            for d in dirs:
                terms.append(law.StencilTerm(-1, 4, ((0, 0), d, d), 0, (1, 0, 0)))
            for a, b in combinations(dirs, 2):
                terms.append(law.StencilTerm(1, 8, ((0, 0), a, b), 0, (1, 0, 0)))
            shape, ns = (12, 12), 2
        else:
            shape, ns, recipe = {
                "ring": ((64,), 2, "arc4b"),
                "glider": ((32, 32), 2, "G1_B4"),
                "well": ((64,), 4, "G2_M1"),
            }[key]
            terms = [
                law.StencilTerm(
                    s,
                    mult if key == "ring" else m,
                    tuple(map(tuple, off)),
                    d,
                    tuple(src),
                )
                for s, m, off, d, src in RECIPES[recipe]
            ]
        spec = law.HomogeneousLatticeSpec(
            shape,
            tuple(terms),
            n_species=ns,
            config=law.ArcheConfig.relaxed(n_species=ns),
            name=key,
        )
    return audit(spec)


def audit(spec):
    csr = spec.compile()
    law.ConstraintAuditor.audit(csr, spec=spec, strict=True)
    return csr, law.FastCSRStepperF64(csr)


def configuration(
    world="wave",
    seed=42,
    mult=3,
    direction=1,
    phase=0,
    heading=1,
    noise=0.0,
    stimulus="pulse",
):
    if world not in WORLDS or type(seed) != int or not 0 <= seed < 2**32:
        raise ValueError("Unknown world or invalid seed")
    if (
        type(mult) != int
        or not 1 <= mult <= 8
        or direction not in (-1, 1)
        or phase not in range(4)
    ):
        raise ValueError("Invalid multiplicity, direction or phase")
    if type(heading) != int or heading not in range(5) or not 0 <= noise <= 0.1:
        raise ValueError("Invalid clock seed")
    if world in ("momentum", "return") and stimulus not in (
        "pulse",
        "negative",
        "none",
    ):
        raise ValueError("momentum preparation")
    if stimulus not in ("pulse", "negative", "offset", "none") and not (
        world in CARRIERS and stimulus in ("random", "aligned")
    ):
        raise ValueError("Invalid stimulus")
    return {
        **(
            {"stimulus": stimulus}
            if world in pol.NAMES + CARRIERS + ("momentum", "return")
            else {}
        ),
        "world": world,
        "seed": seed,
        "mult": mult if world in RINGS else 3,
        "direction": int(direction),
        "phase": int(phase),
        "heading": heading,
        "noise": float(noise),
    }


def cell(m=3, d=1, k=0):
    a = 0.999
    for _ in range(200):
        n = 4 * m * a**3
        a = max(0.0, n / (16 / 11 + n) - 2**-20)
    if m < 3:
        a = 0.82
    z = np.array([[a, a], [-d * a, d * a]])
    for _ in range(k):
        z = np.stack((-z[:, 1], z[:, 0]), axis=1)
    return z


def initial(
    world, seed, mult, direction, phase, heading=1, noise=0.0, stimulus="pulse"
):
    key = "ring" if world in RINGS else world
    csr, stepper = compile_world(key, mult, seed if key == "graph" else 42)
    if world == "return":
        from .search import start

        return csr, stepper, np.pad(start(stimulus), ((0, 0), (0, 2)))
    if world == "momentum":
        from .momentum import seed as prepare_momentum

        return csr, stepper, prepare_momentum(stimulus=stimulus)
    if world in CARRIERS:
        from .carrier import seed as prepare

        if stimulus == "random":
            z = np.zeros((13, 6))
            z[5:7] = np.random.default_rng(seed).uniform(-1, 1, (2, 6))
        else:
            z = prepare(
                side=direction,
                phase=phase,
                d=0.04 if stimulus == "offset" else 0.0,
                pulse={"pulse": 2e-7, "negative": -2e-7}.get(stimulus, 0.0),
                aligned=stimulus == "aligned",
            )
        return csr, stepper, z
    if world in pol.NAMES:
        return (
            csr,
            stepper,
            pol.seed(
                phase,
                offset=0.005 * direction if stimulus == "offset" else 0,
                side=direction,
                epsilon={"pulse": 1e-6, "negative": -1e-6}.get(stimulus, 0),
            ),
        )
    if world in ("roller", "buffered"):
        z = clock_seed(heading, direction, world == "buffered")
        if noise:
            z += np.random.default_rng(seed).uniform(-noise, noise, z.shape)
        return csr, stepper, z
    shape = {
        "ring": (64, 2),
        "well": (64, 4),
        "graph": (36, 1),
        "square": (12, 12, 2),
        "glider": (32, 32, 2),
    }[key]
    z = np.zeros(shape)
    rng = np.random.default_rng(seed)
    if world == "wave":
        z[17:19] = cell(mult, direction)
    elif world == "collision":
        z[13:15] = cell(mult, 1)
        z[45:47] = cell(mult, -1, phase)
    elif world == "hot" or world == "graph":
        z[:] = rng.uniform(-1, 1, shape)
    elif world == "spark":
        z[30:34] = rng.uniform(-1, 1, (4, 2))
    elif world == "square":
        z[5, 5], z[5, 6], z[6, 6], z[6, 5] = (
            (0.70, 0.90),
            (0.90, 0.60),
            (-0.70, 0.90),
            (0.90, -0.60),
        )
        if direction < 0:
            z = z.transpose(1, 0, 2).copy()
    elif world == "glider":
        z[16, 16, 0] = 0.85
        z[15:18, 15, 1] = [0.65, 0.82, 0.65]
        if direction < 0:
            z = z[:, ::-1].copy()
    elif world == "well":
        z[:, 3] = 0.587042
        for _ in range(50):
            z = stepper.step(z.ravel()).reshape(shape)
        z[[28, 29, 35, 36], 0] = 0.80
    return csr, stepper, z
