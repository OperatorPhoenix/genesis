# Can the calibrated quadratic totals extend off background?

From tools/atlas_tools run `python -B -O -m geodesic.encounter_studies.local_check`
and `python -B -O -m geodesic.encounter_studies.local_rank` before inventory.
This is a diagnostic on conserved totals. The native updates are unchanged.

## Finite exact result

Use the paired uniform Carry background, or the h=0 quiet sector of the
21-register medium for reference square weights 7 and 8. Small enough
wave power stays below the field emission threshold in the Taylor test.
Background variables are the mean and reference half-difference for Carry,
and the mean and squared reference radius for the rotating controls.
Use phase-independent coefficients in this reduced description.

A cubic Taylor expansion of a translation-invariant total has an arbitrary
wave quadratic Q and mixed term L with one background and two wave factors.
The background update on this slice is autonomous. The wave update is
W followed at each output by gain 1−δD/10 to first background order.
Consequently no other Taylor coefficients enter the wave quadratic and
mixed equations. Local finite differences on seven sites check the two
linear updates and mixed term, with maximum discrepancy below 4e−8.

For each support diameter R, identify monomials under common translation
and exchange of the two wave factors. Enumerate all mixed terms anchored
at their background factor and all quadratic terms with leftmost site 0.
The matrix takes each monomial to its old value minus its propagated
value through the relevant orders. Output spans are unrestricted. No
cyclic identification or spatial reflection condition is used.

All 21 matrices for R=0 through 6 and the three backgrounds have full
column rank modulo 1000003. All rational denominators are invertible there.
A nonzero maximal minor modulo the prime proves full rank over the reals.
At diameter 6 this rules out all 27 quadratic coefficients even with 534
free mixed coefficients. Disabling only the mixed gain leaves nullity
12 over the finite field at diameter 6. The finite test does not cover
larger spans, unrestricted phase dependence, memory or nonlocal totals.

## Resonance audit

The independent endpoint tests bracket a root of det(I−μ²J) with
1 < μ² < 2 in all three cases. Wave factors q and q and background
factor q⁻² multiply to one. Numerical q values are 3.023343, 3.206762,
3.051060 respectively. These are evaluations of a Laurent identity.
They are not allowed growing periodic launches. The argument requires
a common finite local law on arbitrarily large rings or the infinite line.

On the resonant background eigenvector δD cannot vanish. Otherwise the
second component of the linearized update is unchanged, forcing it to
zero since the eigenvalue is below one. The remaining load coefficient
is positive. The energy factor 1−(μ+1/μ)²/4 and the momentum factors
q−1/q and μ−1/μ are nonzero.

For the two-wave generalization, W(1/r)=W(r)⁻ᵀ. Orthogonal wave vectors
would give a common eigenvector for W(q) and W(1/r), impossible at distinct
positive arguments since the relative diagonal scaling has distinct
entries and the turn mixes both axes. At q=3 the wave matrix has a single
Jordan block. Any commuting matrix has equal eigenvalues there.

## Reference phase and spatial harmonics

For the analytic extension assume the conserved total is defined smoothly
along the entire uniform reference circle in the quiet h=0 sector.
At each phase the wave-free background rotates by θ with cos θ = 3/5.
The wave slice evolves linearly by W there, without a background response
to sufficiently small wave perturbations. Thus its pure wave Hessian
obeys Q(φ+θ)=W Q(φ) W⁻¹ in operator form.

For phase harmonic k and spatial transfer y with yᴺ=1, write β=exp(ikθ).
The block from q to yq obeys βQ(q)W(q)=W(yq)Q(q). If a density of radius
R gives Hessian offsets at most 2R, each side has exponents between
−2R−1 and 2R+1. N>4R+2 suffices to lift this particular equation from
the N roots to a Laurent identity. The mixed cubic requires its own
support bound.

A nonzero block stays nonzero for arbitrarily large positive real q.
The two eigenvalues at q are asymptotic to .6q and 1/(.6q), with the
corresponding substitutions at yq. The intertwining relation therefore
forces the finite nonzero β to equal y or 1/y. Yet Aₙ=5ⁿ·2cos(nθ) has
A₀=2, A₁=6 and Aₙ₊₂=6Aₙ₊₁−25Aₙ. Thus Aₙ≡1 modulo 5 for n≥1.
A nonzero k with βᴺ=1 would give A_|k|N=2·5^(|k|N), impossible.
Only k=0 and y=1 remain. The pure wave Hessian is already uniform
in space and reference phase. Averaging the mixed equation now preserves
that Hessian. This analytic argument concerns the uniform reference
circle. The finite matrix receipts still test the reduced coefficients.
