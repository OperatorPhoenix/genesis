# Fabric replay and local totals

Run from tools/atlas_tools with `python -B -O -m geodesic.encounter_studies.NAME`.
This study uses the four-register signed plane on supplied square wiring.
The background, axis order, stencil and preparations are supplied. No current
from the separate Carry transport law enters the tests.

## Reproduce the four-square observation

Start with `plane` and `guide` and their pinned local research inputs. Follow
with `fabric_native`, `fabric_tail`, `fabric_charge`, `fabric_joint`.
The original sign comparison uses the world with the southbound probe
and the matched world without it. Observations are differences against
the product of two ++++---- sign sequences at each four-tick return.
Positive y points north. The return consists of unary gain 8, horizontal
cubic, unary gain 8 and vertical cubic. For inputs l,a,x,b,r the cubic
numerator before canonical division and shrink is

    4 x³ + 2 a²x + 2 xb² + 8 lab + 8 abr − 8 lxr.

On equal absolute inputs all 32 sign rows have numerator magnitude 16 and
load 32 in cubic units. The rational bracket in fabric_joint straddles a
positive fixed magnitude of the half return. At that exact magnitude the
four-register dynamics at the strobe therefore carry the whole sign state
with all other registers zero. A square consists of four flips on a
spacing-two rectangle. Translation here is relative to the stationary
background. Its signed raw values depend on the site phase.

The full noisy launch reuses the initial noise tile with each defect
inserted once in a larger domain. The one-populated-register specialization
runs through generation 128. At generation 109 the native CSR comparison
starts directly from that continuous patch. It removes four squares together
by flipping their signs and compares the retained interior through 121,
discarding a two-site halo per generation. Outside the 16 translated
sites the maximum difference was 5.56e-17. This finite precision replay
cannot rule out smaller real tails. The earlier guide search tested
individual deletions in the sign dynamics. Shape matches alone do not
qualify as independent travelers.

A single 0.009 dimming leaves the isolated square sign movie unchanged for
12 returns yet creates an off-square amplitude deviation of 0.000503 at the
first. A 1e-6 remaining magnitude and a zero hole both depart from the square
sign prediction by generation two. Neither has the equal-magnitude guarantee.
Of 104 one-site counterfactual launches in the generation-70 background,
26 were guided by the ten-transition test. None of the tested guided shapes
passed the direct two-world deletion test. Six perturbations merged after
one generation in this nonempty background. Removing and replanting the
early tip gives a nonadditive two-site residual at generation 90, also
checked in the uniform-magnitude native patch. This is distinct from the
later separated squares.

## Finite obstruction

Consider vacuum-subtracted totals on finite sign defects, summing arbitrary
real functions of four corners of axis-aligned rectangles with side lengths
one or two independently, with weights periodic modulo eight in both axes.
Multilinear expansion on bits and translation to the componentwise minimum
leave 33 distinct nonempty monomial shapes, each with 64 anchor classes.
This removes duplicate descriptions of the same total, including telescoping
terms. Coefficients may have either sign.

The 344 one-step tests in fabric_charge give necessary linear equations.
The five-input truth table checks that the defect map commutes with every
even translation. Include all 16 even translations modulo eight of each
test. Over the field modulo 1009 their discrete Fourier transform separates
the equations into 16 blocks, one per ordered pair of fourth roots of unity.
Each block has rank 132. Thus the integer system has full column rank
2112 over the reals. This excludes a nonzero conserved total of this form
on the whole shell. Larger stencils, additional amplitudes, other vacua,
other periods and restricted reaction families remain open.

## Frozen scattering challenge

Replay `fabric_reserve`, `fabric_freeze`, `fabric_blind`, then `constraints --save`.
Reservation and both prediction files are hash checked. The Theory prediction
is a separate local research input. The engine oracle iterates the sign rule,
so its success checks the quotient and does not demonstrate inference from
incoming particle descriptors alone. Predictions concern 24 controlled pairs
of opposite horizontal motion with an additional localized flip. Compare the
first departure from the XOR of three isolated sign histories and the final
sign set. Both amplitudes are tested without filtering. The field of view is
144 square with causal padding through generation 24.

All 24 departure predictions matched on both preparations, including 13
nulls. Theory specified 16 complete sets, two fans with counts, band, extrema
and third square, and six partial targets with top row and optional subset.
All specified tests passed. Unspecified debris stays unscored. The frozen
engine predicted all 1200 sign frames and final magnitude errors were at
most 2.23e-16. No claim of generality outside these preparations.
