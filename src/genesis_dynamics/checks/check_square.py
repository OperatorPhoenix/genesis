"""Cross-check the GENESIS Lean witness against the native ARCHĒ stepper.

Run directly with python -B -O tools/atlas_tools/_check_geodesic_square.py.
"""
import re
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

from genesis_dynamics.lab.architecture import ROLLER, clock_seed, clock_spec
from genesis_dynamics.lab.kernel import law
from genesis_dynamics.lab.runtime import winding
from genesis_dynamics.lab.worlds import audit, compile_world


def baseline():
    """The original square stays in place. Test the lower amplitude corner."""
    _, engine = compile_world("square")
    for hand in (-1, 1):
        z = np.zeros((12, 12, 2))
        z[5, 5, 0], z[6, 6, 0] = .75, -.75
        z[5, 6, 1], z[6, 5, 1] = .8 * hand, -.8 * hand
        signs = np.sign(z)
        a, b = .75, .8
        for _ in range(16):
            z = engine.step(z.ravel()).reshape(z.shape)
            u, v = 16 * a * a * b, 8 * a
            a, b = u / (16/11 + u) - 2**-20, v / (16/11 + v) - 2**-20
            signs = signs[..., [1, 0]] * [-1, 1]
            np.testing.assert_allclose(z, signs * [a, b], atol=1e-12, rtol=0)


def check_symmetry(terms):
    """A quarter turn and a reflection generate D4. Cubic inputs commute."""
    def image(transform):
        return {(s, m, d, tuple(sorted((*transform(y, x), c)
                                      for (y, x), c in zip(p, cs))))
                for s, m, p, d, cs in terms}
    reference = image(lambda y, x: (y, x))
    if len(reference) != len(terms) or any(
        image(f) != reference for f in (lambda y, x: (x, -y), lambda y, x: (y, -x))
    ):
        raise ValueError("Duplicate terms or incomplete D4 orbit")


def expansion():
    """Read Lean's X stencil. Y uses precisely X evaluated on (y, -x)."""
    path = (Path(__file__).resolve().parents[1] / "_lean/MovingSquareLaws.lean")
    rows = path.read_text(encoding="utf8").split("def wiring : List Cubic := [", 1)[1]
    for line in rows.split("]", 1)[0].strip().splitlines():
        positive, *tokens = re.findall(r"true|false|-?\d+", line)
        if len(tokens) != 9:
            raise ValueError(line)
        sign = 1 if positive == "true" else -1
        offsets = tuple((int(tokens[i]), int(tokens[i+1])) for i in range(0, 9, 3))
        channels = tuple(int(c == "true") for c in tokens[2::3])
        yield sign, 8, offsets, 0, channels
        yield sign * (-1)**sum(channels), 8, offsets, 1, tuple(1-c for c in channels)


def contact():
    """Check the infinite-line local prediction on a ring away from its seam."""
    terms = []
    for i in range(2):
        terms.append(law.StencilTerm(1, 8, ((0,),), i, (i,)))
        for side in (-1, 1):
            for m, j in ((3, i), (1, 1-i)):
                terms.append(law.StencilTerm(1, m, ((0,), (0,), (side,)), i, (i, i, j)))
    spec = law.HomogeneousLatticeSpec(
        (12,), tuple(terms), n_species=2, config=law.ArcheConfig.relaxed(n_species=2)
    )
    csr, _ = audit(spec)
    for sign in (-1, 1):
        for a in (Q(1, 8), Q(2, 11), Q(3, 4)):
            def profile(sites, after):
                result = []
                for i in range(12):
                    k = int(i-1 in sites) + int(i+1 in sites)
                    u = a if i in sites else Q(0)
                    if after and u:
                        u = ((8*a + k*(3+sign)*a**3) /
                             (Q(16, 11) + 8*a + 4*k*a**3) - Q(1, 2**20))
                    result.extend((u, sign*u))
                return result

            for sites in ({4, 5}, {6, 7}, {4, 5, 6, 7}):
                actual = law.step_exact_fraction(csr, profile(sites, False))
                if list(actual) != profile(sites, True):
                    raise ValueError("Dimer response mismatch")
            delta = actual[8] - actual[10]
            if (delta > 0) - (delta < 0) != (
                int(sign == -1 and a > Q(2, 11)) - int(sign == 1 or a < Q(2, 11))
            ):
                raise ValueError("Unexpected contact crossover")


def frames_and_pulses():
    """Check headings, clockwise winding, and a bounded disturbance sequence."""
    _, engine = compile_world("roller")
    rng = np.random.default_rng(42)
    for heading, shift in enumerate(((0, 0), (0, 1), (1, 0), (0, -1), (-1, 0))):
        for hand in (-1, 1):
            z = clock_seed(heading, hand)
            exact = z.copy()
            bound = 0.0
            for tick in range(32):
                delta = 4e-12 if tick == 0 else (1e-12 if tick < 16 else 0.0)
                disturbed = z + rng.uniform(-delta, delta, z.shape)
                z = engine.step(disturbed.ravel()).reshape(z.shape)
                exact = np.roll(exact, shift, axis=(0, 1))[..., [1, 0]] * [-1, 1]
                bound = .486 * bound + 209 * delta
                # Allow for the float64 stepper's rounding floor.
                np.testing.assert_allclose(z, exact, atol=bound + 2e-15, rtol=0)
                np.testing.assert_array_equal(z == 0, exact == 0)
                centered = np.roll(z, tuple(-x*(tick+1) for x in shift), axis=(0, 1))
                patch = centered[[5, 5, 6, 6], [5, 6, 6, 5]]
                if winding(patch) != hand:
                    raise ValueError("Unexpected contour winding")
    for broken in ([[1, 0], [-1, 0], [0, 1], [0, -1]],
                   [[1, 0], [0, 1], [0, 0], [0, -1]]):
        if winding(np.array(broken)) is not None:
            raise ValueError("Broken contour assigned a charge")


def exact_examples():
    """Exercise active cancellation, scalar shunting, and neutral polarization."""
    terms = [(1, 1, (0,)), (1, 1, (1,)), (1, 3, (2, 3)), (-1, 2, (2, 2, 3))]
    a = [Q(2, 11), Q(0), Q(1), Q(0)]
    b = [Q(0), Q(2, 11), Q(0), Q(1)]
    both = [u + v for u, v in zip(a, b)]
    for size in (2, 4):
        spec = law.GeneralHypergraphSpec.from_incoming(4, [terms[:size], [], [], []])
        csr, _ = audit(spec)
        ja, jb, joint = [law.step_exact_fraction(csr, x)[0] for x in (a, b, both)]
        if not (0 < joint == Q(1, 5) - Q(1, 2**20) < ja + jb):
            raise ValueError("Hidden active increment failed")

    def read(s, d):
        return law.shrink_tau_exact(Q(1, 2**20), s / (Q(16, 11) + d))

    for x in (Q(-1, 2), Q(0), Q(1, 2)):
        s = 8*x**3
        if (abs(read(s, abs(s) + Q(1, 8))) < abs(read(s, abs(s)))) != (x != 0):
            raise ValueError("Unexpected cubic return")

    total, hub = Q(18266762562340673, 10**18), Q(34606551457742457, 10**17)
    for ratio in (-Q(1, 50), Q(0), Q(1, 50)):
        split = ratio * (2*hub-total)
        x, y, b = (total+split)/2, (total-split)/2, hub
        for _ in range(4):
            s = x+y
            offset = 7*b**3 - 76*s*s*b
            load = 32*s*b*b + 39*b**3 + 76*s*s*b
            x, y, b = [read(32*b*b*z + offset, load) for z in (x, y, b)]
            if min(x, y, b) <= 0 or (x-y)/(2*b-x-y) != ratio:
                raise ValueError("Active polarization changed")


def main():
    baseline()
    contact()
    exact_examples()
    frames_and_pulses()
    direct = list(expansion())
    if len(direct) != 104:
        raise ValueError("Incomplete Lean stencil")
    worst = 0.0
    for buffered in (False, True):
        terms = direct
        if buffered:
            terms = [(s, m, p, d+2, c) for s, m, p, d, c in direct]
            terms += [(1, 8, ((0, 0),)*3, i, (i+2,)*3) for i in range(2)]
        check_symmetry(terms)
        for n in (7, 12):
            spec = clock_spec(buffered, ROLLER, n)
            if terms != [(t.sign, t.mult, t.offsets, t.dst_species, t.src_species)
                         for t in spec.terms]:
                raise ValueError("Lean/runtime stencil mismatch")
            _, engine = audit(spec)
            for heading in (0, 1):
                z = clock_seed(heading=heading, buffered=buffered, n=n)
                # Independent of the runtime's compass and seed constants.
                lo = n // 2 - 1
                glyph = ([[[1, 1], [-1, 0]], [[1, -1], [-1, 0]]] if heading
                         else [[[1, 0], [0, 1]], [[0, -1], [-1, 0]]])
                signs = np.zeros_like(z)
                signs[lo:lo+2, lo:lo+2] = np.tile(glyph, (1, 1, 1 + int(buffered)))
                np.testing.assert_array_equal(np.sign(z), signs)
                expected = z.copy()
                for _ in range(2*n):
                    for _ in range(1 + int(buffered)):
                        z = engine.step(z.ravel()).reshape(z.shape)
                    expected = np.roll(expected, heading, axis=1)
                    pairs = expected.reshape(n, n, -1, 2)
                    pairs[:] = pairs[..., [1, 0]] * [-1, 1]
                    np.testing.assert_allclose(z, expected, atol=1e-12, rtol=0)
                    worst = max(worst, float(np.max(np.abs(z - expected))))
    print(f"GENESIS direct and buffered expansion and orbit checks PASS, max error {worst:g}")


if __name__ == "__main__":
    main()
