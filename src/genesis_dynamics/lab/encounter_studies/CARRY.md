# Carry on a supplied periodic line

From tools/atlas_tools run the following before inventory. The rule uses
12 unary terms on each of 12 receivers per site, including shunts.
All native launches are autonomous. Numerical diagnostics never change a tick.

```
python -B -O -m geodesic.encounter_studies.rail
python -B -O -m geodesic.encounter_studies.rail_trials
python -B -O -m geodesic.encounter_studies.rail_gauge
python -B -O -m geodesic.encounter_studies.constraints --save
python -B -O -m unittest geodesic.encounter_studies.test_constraints
```

## Balance and scope

Write each duplicated pair as u±r, u±x, u±y. In the positive active
branch the common denominator is

    D_j = 16/11 + 18u_j + 4r_j + 8(u_left + u_right).

The unequal reference weights 6,2 add 4r. The preliminary value
(10−16/11)/34 fails to fix D at 10. With τ=2⁻²⁰ set

    U = (10−16/11−10τ)/36
    R = U/2 + 5τ/2
    u' = (8u+4r)/D − τ
    r' = 10r/D
    (x',y') = (6x_left−8y_right, 8x_left+6y_right)/D.

U,R return exactly. Thus x'²+y'²=x_left²+y_right² on this sector.
The periodic sum is preserved and a sum below .01 bounds every signal
magnitude by .1 < U, keeping all signal outputs positive. U−R is
also positive. This finite-amplitude identity uses the full nonlinear
update. It concerns the signal norm, not total rail power. Native Fraction
checks cover 12 updates of a packet with sum 61/10000 at N=3,5,8.
A 32-site binary64 control had relative drift below 1e−11 over 4096 ticks.

## Local sign symmetry and failure tests

At any site negate all four reference entries. Negate and exchange the
two entries within every local signal pair. This preserves the signed
signal differences and absolute pair loads seen by neighboring receivers.
Local reference outputs negate and the local signal outputs exchange and
negate, since shrink is odd. This argument does not need paired inputs.
The row test verifies every single-site generator on N=3,5,8,32.
There are also 64 arbitrary-state rational comparisons at N=3. Separately,
the first two reference inputs admit the invisible displacement (δ,−3δ)
while both stay positive. This leaves their weighted sum and load fixed.

For active positive paired states the local squared gain is (10/D_j)².
A uniform shift of .02 in all means preserves the reference-normalized
sum to numerical precision. A local mean shift of .02 at site 1 leaves
94.845% of the original signal sum after 768 ticks. Alternating ±.02
leaves 100.468%. The reference background returns within 1e−12 in both.
Even normalizing each local signal by r fails in general. For the packet
in rail.py with r at the receiving site increased by .02, the one-step
ratio of normalized sums is exactly (R/(R+.02))², about .73238.

## Basin diagnostics

At N=32, independent bounded additive perturbations of .001,.03,.1
on every initial coordinate each gave 32/32 background returns within
1e−8 by tick 513. At .1 only 22/32 stayed fully positive after tick 1.
These are finite samples. No assertion of uniform attraction follows.

With independent positive and signed uniform launches (32 each), none
returned to the all-positive reference by tick 513. Site orientations
measured by the first reference sum stabilized by tick 37 through 2048.
After applying the local sign convention only 3 positive and 1 signed
sample met the 1e−8 background tolerance at tick 2048. Every trial had
at least one local sign mismatch or zero after tick 512. A reference fit
alone cannot certify permanent membership. The unfiltered histories are
in the rail_trials and rail_gauge receipts. No emergent geometry or
gravitational identification follows.

## Current on compact packets

Run `python -B -O -m geodesic.encounter_studies.rail_current` before inventory.
For the uniform active sector predict E,P from the initial signal alone.
The independent measurement takes V from the next native frame minus .6
times the spatial neighbor average of the current frame. W is .6 times
the centered spatial difference. Per component the density is
(V²+W²+.64z²)/2 and signed momentum is −VW. The link flux for either
quantity uses the first component here minus the second at the next site.

On 37 sites, one impulse and four seeded packets, all their reflections
and a seam-straddling translation pass ten rational continuity checks
each. Both totals and signal norm stay constant. The energy first moment
increments by P minus 37 times the flux through the periodic cut.
The impulse x=1/20 alone gives E=41/20000 and P=9/20000. Its energy
centroid advances 9/41 per tick away from the cut. The signal norm
centroid advances 1 then −7/25. Reflection reverses P. These packets
have positive slack in E²−P²−.64EN. This validates one predictive density
on a finite test roster. Uniqueness and mechanical mass remain open.

## A separate 21-register medium

Run `python -B -O -m geodesic.encounter_studies.medium_trials` and
`python -B -O -m geodesic.encounter_studies.medium_response` before inventory.
The full signed control uses 648 terms per site. Native Fraction checks
on five nonuniform sites verify the mean, emission, and both dot and
determinant identities at three steps for each return sign. On the
positive paired branch the reference and transported signal each see
the same matrix with diagonal 6 and off-diagonals −B,B divided by D.
A nonzero stationary reference radius hence fixes D²=36+B².

Homogeneous starts require positive squared radii below u². The fields
.01,.04,.2,.3 pass for both signs, with maximum trajectory error below
2e−14 over 256 steps (1024 for .04). Arbitrary h is unsafe. At .4 the
proposed wave radius exceeds u for both signs.

At h=.04 increasing the initial wave x at site zero by .005 changes the
normalized reference determinant three sites away by over .0002 within
16 updates. Removing emission, removing return, or preserving the return
load while turning its signal into a shunt keeps that difference below
1e−12. Each intervention uses its own unperturbed control. This probes
a response channel, not arbitrary control of the medium.

The homogeneous and alternating four-coordinate radial responses were
estimated by centered differences at 1e−5 and 1e−7 on four sites.
Alternation exchanges the two spatial classes under either channel shift.
For h=.04 the alternating spectral radii were 1.018119 (minus), 1.016165
(plus), and 1.017129 (shunt). These are numerical derivatives. A single
+1e−7 reference amplitude shift at zero first made a rail nonpositive
on rings of 31,32 sites at ticks 923,926 (minus) and 1033,1048 (plus).
Seven sites stayed positive to 1800 for both signs. A reference phase
rotation alone leaves the ideal radius fixed. These observations concern
the positive sector. They do not establish irreversible decay or an
attracting common background. The periodic line and coefficients are supplied.

## Weight seven and the hidden wave pattern

Run `python -B -O -m geodesic.encounter_studies.medium_seven` then
`python -B -O -m geodesic.encounter_studies.medium_long` before inventory.
Only the four reference square weights per paired row change. At h=.04
recalculate squared reference radius as ((L−4)u+Lτ−28u²)/14.

The alternating radial estimate becomes .976789 for minus and 1.000496
for plus. At N=64, minus, a local reference or wave amplitude increment
of 1e−5 produces field spreads .04850 and .04876 respectively at tick
4096. Both remain in the positive sector. Longest-wavelength cosine
modulation of initial x at 1e−7 gives negative fitted rates for N=16,
20,24,32 and positive rates for 48,64,96. At N=64 the rate is about
.003406 per tick for amplitudes 1e−9,1e−7,1e−5. Fits use log RMS of the
first spatial harmonic in eight 128-tick blocks, sampling every eight
ticks. These are finite growth tests without an asymptotic stability claim.

The uniform and ++-- launches have the same local squared wave amplitude,
field, and reference through 1024 steps within 4e−14. Initially y=0.
Applying the compact-packet energy with a=6/L and b=B/L gives energy
per unit norm .635356 (minus) or .644572 (plus) for the uniform wave
and 1 for the striped wave. This comparison holds on the stationary
medium. No conservation law on changing backgrounds is assumed.

For matched modulation, apply the signs after adding the cosine. This
preserves initial local wave power between the two patterns. At N=64,
minus, 1e−7 modulation, field spread at tick 2048 is .00055689 for
uniform versus .00000027534 for matched stripes. The separate additive
stripe control changes initial power differently. Matching instantaneous
field and power therefore fails to determine the future response.

### Blind size holdout

Run `python -B -O -m geodesic.encounter_studies.medium_long --holdout`.
This preserves the original 1024-tick fit window, h=.04 and uniform
1e−7 cosine modulation. Both signs were frozen before comparison.
The native trace JSON SHA-256 was
ead3c4a10e3b1d8d6b11c80b1445a61902ee4060aa6de7f6e07f75c8535c3667.
All 12 signs agreed with the independent recurrence, with maximum absolute
rate discrepancy below 4.87e−12. These are finite-window rates.

| N | Minus | Plus |
|---|---:|---:|
| 36 | −.000120640 | .000187789 |
| 38 | −.000604895 | .000257674 |
| 40 | .000168296 | .000255514 |
| 42 | −.000784372 | −.000117718 |
| 128 | .001980624 | −.000382903 |
| 256 | .000747153 | −.001298520 |

## Reciprocal power feedback on twelve rails

Run `python -B -O -m geodesic.encounter_studies.reciprocal` and
`python -B -O -m geodesic.encounter_studies.reciprocal_weak` before inventory.
Six extra terms per row contribute 4s k to the numerator, with s=+1,0,−1,
and 8u² to the load on positive paired states. Here k=x²+y², v is the
reference half-difference, and U is the positive root of
8U²+36U+16/11+10τ=10. R=U/2+5τ/2. The three rules share the load.

A single x impulse a at zero gives first mean increment .4s a², and
gain changes at the origin and neighbor approximately −.86465s a² and
−.32s a². On tick two the returning x differs from −.64a by about
.55338s a³ while the tip at +2 remains .36a. Coefficients are resolved
at a=.001. Smaller differences run into binary64 cancellation.

On a five-site ring with uniform u=.227, v=.113, x at 0 equal to .05 and
y at 2 equal to .025, exact rational updates preserve the sum of k/v²
for two ticks. Tick three ratios to launch are .997635714, 1, 1.002374404
for positive, shunt and reversed feedback. The identity can fail before
any rail leaves its positive branch.

For uniform .04 waves on 24 sites the normalized sum stays constant to
roundoff through tick 16384. Raw power approaches .973985 or 1.027825
of launch for positive or reversed feedback. At 2048 a localized .04
packet instead retains .786064 or 1.406462 of the normalized sum.
Equal-total-power uniform controls retain unity. Reversed .12 and .2
packets leave the positive sector at 646 and 106. With a single +1e−7
amplitude error on uniform .04 and .12 launches, reversed feedback exits
at 9733 and 867 respectively, while the unperturbed, positive-feedback
and shunt controls stay positive through 16384. Failure times denote the
first nonpositive rail. These tests do not rule out other conserved totals.

## Eight-register product control

Run modules geodesic.encounter_studies.product and product_trials from
tools/atlas_tools. These are different rules from additive Carry. With
w=0 or 1 each native row uses 32 or 38 terms. On positive paired inputs
the product of the two reference differences factors out of the entire
signal update after division by the new reference. Thus normalized
transport has exactly the free turn even with a changing background.
Five sites, six rational steps each give the same totals E=7461/500000,
P=1671/500000 and N=189/10000 with both local continuity equations.

Exact bounds use .1≤r≤.15, 1.199≤u/r≤1.21 and global normalized L2
norm at most .2. Uniform bounds on r' are .101432 through .141262
and on u'/r' are 1.199990 through 1.208994, rounded outwards.
The five-site launch box with independent ±1e−6 coordinate deviations
in product_trials enters on tick one by rational interval arithmetic.
Duplicated rows and common means enforce pairing on that positive image.

At 32 sites the nonuniform normalized packet differed from free transport
by less than 7e−14 through 4096 ticks. Versus an empty wave on identical
wiring, mean and reference both changed by more than .0002 with feedback,
and less than 4e−16 without. All 32 small independent jitter starts per
rule entered the box by tick 64. None of the 32 positive, 32 signed,
32 overload starts or the low-amplitude control per rule did. Lack of
entry by the cutoff does not establish nonentry forever.

## Two banks with a local field

Run `python -B -O -m geodesic.encounter_studies.two_bank` before inventory.
Each site has 8 A, 14 B and one h register. A writes B by the product
rule without local power terms. B writes A locally, using the rotation
with cosine (1−h²)/(1+h²) and sine 2h/(1+h²). The nonnegative field reads
two neighbors and local A power. Every register is updated by native
terms. Three Fraction steps on a separate nonuniform five-site case
verify all outputs against the reduction.

On 48 sites use u=.15, r=.125 on both banks. Launch only A, with
normalized x=.18 at 0 and y=.18 at 13. Compare the joint trajectory,
both isolates and vacuum. At tick 9 the B leading sites 5,8 see h
increments of 3.40370e−6 over their own isolates. At tick 10 normalized
A direction changes by up to 1.26470e−7 at unchanged power to roundoff.
At tick 11 each tip 6,7 loses 3.52083e−9 in normalized B power and
sites 4,9 gain that amount. Wave support can advance at most six sites
by then, so the two wave cones are disjoint. The field can advance every
tick. Numerical spill outside the cones is below 1e−12.

Turning emission into a shunt or making the B-to-A turn the identity
while retaining the load leaves mixed normalized differences below 1e−12
through tick 11. This is a finite response through the field. Neither
long-term drift nor a universal interaction law is established.

## Selection on the homogeneous 23-register family

Run `python -B -O -m geodesic.encounter_studies.sign_family` and then
`python -B -O -m geodesic.encounter_studies.sign_launch` from tools/atlas_tools
before refreshing constraints.

On a steady positive background at h=1/65536, constant wave power on three
distinct unoriented input lines forces the two-step Gram matrix to equal I.
Clearing denominators and reducing successively modulo 65536 recovers each
coefficient because the absolute bounds are at most 3272. The integer census
gives 8 signed permutations F0 and 16 choices of 10W with entries of magnitude
6 and 8. Of 640 eligible coefficient tuples, 384 give constant F. The other
256 require g=1 and F=F0 times a rotation by plus or minus 2 atan(h).
Counting ordered linear sign assignments instead gives 33408. Half the tuples
reverse orientation, so a single time parity can visit at most two lines for
those tuples. Eligibility alone cannot guarantee a three-line launch.

The native test uses F0=I, positive turn and 10W=((6,-8),(8,6)).
The receipt includes a rational reference bracket, the initial site and all
nine binary64 runs on a 16-site ring. With the field initialized once, the
quadratic sample determinant at ticks 0,2,4 was 1.22883 and maximum field
error through tick 2048 was 6.45e-17. Increasing A x by 1e-6 everywhere
changed the field by up to 3.26e-8. At one site the same kick left a field
spread of 6.27e-9 at tick 2048. These are finite sensitivity tests on one
prepared wiring. Asymptotic stability and spontaneous selection remain open.

## Single field flash

From tools/atlas_tools run `python -B -O -m geodesic.encounter_studies.flash`.
The receipt uses normalized A contrasts divided by the threshold radius, so
multiply all quadratic totals by radius squared for ordinary A units.
At site 0 the launch direction is (-3/5,4/5), length 1.01 or 0.99 in these
units. Site -1 carries (0.04,-0.04). The matched angle cut keeps the field
and load and suppresses its turn. Native 512-site runs end before the seam.

At 1.01 only site 0 emits, only at tick 1. The reference rails recover
within 1e-13 by tick 10. Across even pairs (2,4) through (498,500), signed
active-minus-cut changes retain positive E and negative P. The 0.99 control
has zero difference. Exact rational free-current evaluation immediately
after the ideal turn gives the signs independently and gives zero E change
for the x-only probe. The native run checks finite persistence. For either sign of the
probe y component, 250 inverse free steps peak at 0.9696. Changing the
source direction to (3/5,4/5) instead gives 1.01 one step back. Only the
normalized free walk is inverted. Extension by free conservation requires the field to stay off and the rails active.

### Fixed incoming totals

Run `python -B -O -m geodesic.encounter_studies.flash_rank`. Three separated
remote packets compensate changes in the two probe components p,q. Exact
polarization of the reduced jump gives (A p q, B p^2 + C p q) for energy
and momentum with the coefficients stored as fractions. The determinant
-2 A B p^2 is nonzero at the baseline and the compensating weights are
strictly positive there. This gives a local open set of post-flash changes
at fixed incoming totals under the single-turn reduction. Five native
launches on 128 sites share the same field through tick 64. Equal field
histories for all future ticks require a separate no-reflash argument.

### Point scattering and outgoing radiation

Run `python -B -O -m geodesic.encounter_studies.passive`. Give the free
return center x=(.01,0) and fix the two spectators at offsets -2,+2 with
sum w. For a change d=y-x only at the center the free current gives

    delta E = .82 |d|^2 + (1.64 x - .18 w) dot d.

At w=(82/9)x every nonzero response increases E. An additional nonnegative
additive outgoing term therefore cannot restore balance at fixed incoming
energy. A change elsewhere, interference, a different energy definition or
an incoming reservoir falls outside this test. Adding or subtracting 2 Jx
to w switches the sign for the positive turn while leaving its center
response and observed field unchanged. Fractions resolve the energy sign.
Native frames check the center and field separately through tick 2 and
tick 64 respectively. The half and erased amplitudes are diagnostic
substitutions only.

### Local quadratic corrections

Run `python -B -O -m geodesic.encounter_studies.jet_control` for finite
diagnostics. The unknowns are all unordered quadratic input monomials
in each output neighborhood after undoing free transport. Each site has
independent coefficients. Collect cubic coefficients of (M z) dot Q(z)
for each selected current Gram matrix M. Full column rank modulo a prime
certifies zero real kernel on that ring. Positive modular nullity alone
only bounds real nullity from above.

On 13 sites at radius three every pair leaves 52 modular directions,
and the triple leaves none. Cross products of any two current gradients
restricted to three coordinates on adjacent sites supply real pair-only
examples. On six sites at radius two all even sites see the whole even
sublattice. A skew rotation of its uniform mode times the sum of even x
is a nonzero wrapped quadratic jet. These are cubic-order tests only.

The separate four-site rational diagnostic checks the degree 5/4
alternative directly on the current totals. It changes only four
projections. No diagnostic here changes the native update or establishes
an all-radius rigidity result.

## Free Carry12 blind phase challenge

Run `python -B -O -m geodesic.encounter_studies.carry_reserve` then
`python -B -O -m geodesic.encounter_studies.carry_blind` with the original
pinned Theory forecast. The incoming second vector changes global sign
within each pair. All pointwise N,E,P values agree initially. Relative sign
is absent from that readout. The full two-component state retains it.

The 128-site ring has causal padding. The exact free oracle uses integer
numerators with scale 1000 times 5 to the tick. The native register check
reads velocities from adjacent frames and accumulates oriented flux through
both edges of [left-1,right+1]. All three regions and their differences
agree with the frozen fractions for all ten preparations. The first local
power difference occurs at half the separation plus one tick. Maximum
absolute native flux reconstruction error was below 2.06e-17. These are
calibrated free-sector interference tests. They do not establish scattering
from a nonlinear interaction or any property of the sign fabric.

## Prepared focus and finite quotient tests

Run `python -B -O -m geodesic.encounter_studies.carry_focus` for the
24-step free preimage and 48 autonomous native ticks. The original
128-site calculation is checked on 160 sites for the controls. Stream
weights use half the positive GeodesicStreamLaws mass. With the origin
at the impulse site, energy variance is 625/1681 + 9t²/41 and the two
stream centers are -20/41 plus or minus 15t/41. Unit site-power fraction
at the focus does not imply zero spatial variance of the energy.

A right-half polarity flip preserves initial site powers. A second
control rotates every initial vector by the same angle. For preimage z
and quarter turn J choose k = 1 - P(z+Jz)/P(Jz) and launch
(z+kJz)/sqrt(1+k²). Exact quadratic checks match initial site powers and
global N,E,P. At the scheduled focus the strongest site holds only 26.3
percent. The concentration is temporary and requires prepared phases.

Run `python -B -O -m geodesic.encounter_studies.fiber_checks` after both
blind studies and the fabric charge test. The reusable fibers.test_fibers
groups equal incoming keys within one wiring, clock and state grain,
partitions by held readout histories and returns the first divergence of
each conflicting pair. Supplying full state keys and candidate initial
totals also detects equal-time mergers incompatible with conservation.
Use exact immutable keys. Caller-supplied partial observations do not
qualify as complete merger states. Singleton keys are untested. Survival
is finite and relative to the declared observations.

## Conditional return screen

Run `python -B -O -m geodesic.encounter_studies.trap_checks`.
Use trapping.screen before classifying a translated return. Supply two
densities and oriented bond currents on the same clock and interval. The
test requires local continuity, constant totals E,P and no seam flux.
Write M,B for the first moments, U,L for spatial sums of outgoing bond
currents. A common unwrapped translation leaves E B - P M invariant.
The mean of E L - P U must then vanish. No equality of U and P is needed.

The numerical screen returns missing for failed prerequisites, reject for
resolved nonzero drift and unresolved otherwise. It tests only the declared
interval and readouts. A zero drift cannot certify a bound state. Select a
tolerance appropriate to the current scales. The separate free_reference
function requires justified compatibility with free Carry and unchanged
N,E,P. Only then is the required mean shift -G relative to that calibration,
and only full release to free propagation gives the variance coefficient
G/E². No force or compensating term is applied during evolution.

## Negative turn on the 23-register rule

From tools/atlas_tools use python -B -O -m geodesic.encounter_studies.NAME.
Use gap_refine for independent equation and 16-tick checks, gap_mode for
long runs and cuts, gap_escape for padded random phase controls, gap_release
for initial-only perturbations, and gap_tracks for the reflected release.
The seed is the pinned new128 Theory profile. The older candidate64_1
was rejected because dividing the reference equation by 1+h² requires
scaling the leak too. The native denominator is C+50v(1+h²)+40vh.

Only the linear cross signs on B-to-A turns reverse. The supplied input
includes a fixed lattice, paired registers, nonlinear feedback and a
prepared spatial profile. Reconstruct B from the prior A with negative
wave at index 7. The signal pairs swap at tick 8. The full state returns
at tick 16 to 4.17e-16. The native 128-site ring stays within 2.34e-12
of the reference frames through 4096 ticks. Initial amplitude shifts of
one percent retain over 99.94 percent of normalized power in radius eight
but drift in phase. These are finite replay results only.

On the padded 512-site domain at tick 208 the prepared launch retains
99.956 percent within radius eight. Emission cut, angle cut and opposite
turn retain 36.47, 35.49 and 14.43 percent respectively. With zero
initial field and uniform quiet references the same normalized wave still
retains 99.895 percent. The cuts change the rule and are diagnostic only.

### Release on unchanged wiring

The transported quantity is squared normalized A and B signal summed
over both banks. It has oriented current x_A(j)^2 - y_A(j+1)^2 on the
active sector. Incoming and outgoing fractions use the signed integral
of that current across each cut divided by the initial total. The code
also checks accumulation directly against exterior populations. No
binding energy or Carry momentum is assigned.

Swap both signal pairs of A at launch on sites j mod 4 in {1,2} relative
to center. Every initial site power and the field are unchanged. At tick
240 the net fractions beyond radius 64 are 0.15819 left and 0.83574
right. Alternating every other site instead is a null control. At tick
432 on 1024 sites the strongest separated 17-site windows are centered
at -131 and +109, holding 15.55 and 71.45 percent. The right window slows
and loses power. Reflection reverses positions and maps (x,y) to (-y,x).
The full reflected replay agrees through tick 432 within 1.08e-14.
Tracking peaks does not establish rigid translation or asymptotic stability.

### Held phase profiles

The eight separate smooth launches in gap_reserve were sealed before
forecast and native evolution. Run gap_blind with the pinned forecast
and source to score six signed exports and one maximum window per case.
The maximum error across 56 full predictions was 8.89e-15 or less. These
predictions use the reduced recurrence. The separate gap_readings receipt
exposes only the requested traces for limited exterior prediction. Each
row records h and reference contrast at both signs of site 8 through tick
184, and x_A(+r), y_A(-r) at even ticks through 184 and 174 respectively
for r=8 and r=32.

Run gap_review to join the pinned Theory exterior scores to the native
exports and to replay the archived rejected 64-site input at tick one.
Its error is 0.000282484 versus 2.78e-16 on the corrected 128-site input.
Both seeds remain local research artifacts. The nonlinear reconstruction
uses the known exterior initial state and signed radius-eight ports through
tick 184. Its largest export error was 7.83e-15. Free exterior approximations
from radii 8 and 32 got the heavier side in all eight cases but missed
magnitudes by up to 0.05356 and 0.07652. The unsigned control got six sides
right and missed by up to 0.25323. These outcomes score the specified
predictors. They do not exclude every possible unsigned estimator.

### Cold formation screen

Run cold_screen, cold_native, cold_review and cold_spin in order. The
launches use quiet uniform references, zero field and compact signal
contrasts only. Seed 78324 supplies six draws for each of five preparations
(single, adjacent pair, four, seven with random magnitudes, five per bank).
Two amplitude scales and two phase settings give 120 entries, 90 unique
inputs because some aligned controls repeat. Each runs under negative turn,
positive turn and turn disabled. The reduced screen stops being evidence
at the first loss of positive rails. Three, three and two unique starts
respectively left that sector. They stay in the denominator.

For the negative turn, 15 of 30 distinct aligned and 1 of 60 random-phase
starts kept at least half the power in radius eight on every eighth tick
from 112 through 176. Neither control family did. This is an exploratory
threshold. Native follow-up selected examples after screening, including
one guard failure. It measures two-tick signed area per site and reports
the strongest fixed site by minimum amplitude over even ticks 192 to 352.
That site and time window are selected diagnostics. Principal angles near
pi are ambiguous. Neither window tracking nor angular advance establishes
a periodic orbit.

Case 51 starts x_A=.95 at -2,-1,0,1 and nothing else in either wave.
The best 17-site interval holds at least 86.25 percent at late samples.
Site +9 turns in one direction for 80 two-tick increments. Case 114 uses
mixed random amplitudes and phases and has sustained local rotation at +2.
For case 83 high aggregate concentration coexists with sign reversals in
the chosen local angle. The measured eight-tick residuals exclude treating
these sampled histories as the prepared gap orbit.

On positive paired rails the four moving classes are 2j-t for A and
2j-1-t for B modulo four. Their separate squared powers constrain what
can occupy a single class or one timing parity. In case 115 the larger
parity has 57.20 percent while a single 17-site window holds 87.42 percent
at tick 352. Spatial concentration alone cannot identify a single object.

### Negative-turn flash and power drift

Run flash_drift for a 1024-site native comparison through tick 512. The
source has direction (3,-1)/sqrt(10) and threshold ratio 1.02. Its left
neighbor supplies (0.9,0) in the same units. Reflection includes a positive
quarter turn. The angle cut preserves the sole field event at tick one.
At sampled even frames the free continuation velocity is measured from
Fourier eigenphase slopes weighted by modal powers, and checked by applying
the inverse kernel to the spatial gradient through distance 40. Units are
sites per two native ticks. The predicted direct velocity difference is
1.7989933e-8. The actual centroid difference at tick 512 divided by the 255
post-turn steps is 1.80759e-8. The former is conditional on continuing
freely. The latter includes finite-time oscillations. The check does not
infer an infinite-time limit from a ring trajectory.

### Zero incoming free drift in both timing classes

Run flash_null once, then null_review. The trigger is unchanged. Supply
x(-1), y(+1) in ratio 3 to 1 with joint probe length 0.9 in threshold
units. Removing the common inverse square root of ten lets the exact
compact bilinear check use fractions. Each incoming class separately
has zero P and zero inverse-kernel velocity. The post-turn reduced change
is zero in N,E and +3.7449646e-8 in P in threshold units. The asymptotic
velocity change under free continuation is +2.24874177e-8 per walk.

The single native batch on 1152 sites through tick 1024 has one field
event per run. The centroid moves even in the disabled control. Over
even ticks 2 through 1024 the direct raw regression slopes are -5.717371e-6
active and -5.739859e-6 disabled. Their difference is +2.248803e-8.
Reflection gives -2.248827e-8 for the difference. The free projection
is a long-run quantity, distinct from instantaneous rest and the raw
finite-window slope. No inference of a conservation failure for the
entire interacting system follows from this measurement alone.

## Reduced scattering and velocity

Run `python -B -O -m geodesic.encounter_studies.velocity_checks` from tools/atlas_tools.
For lossless linear U compared to free evolution at common time, use
`velocity_bound.exclusion` with change = norm(U-I) and outside = norm of
the rows outside a chosen m-site interval, using the same operator or
Hilbert-Schmidt norm throughout. With n = ceil(m/2), the proposed floor
on norm(U* V U - V) is a(1-a^2) max(0,change-4 outside)/(8 n^2).
Exclude preservation within the requested tolerance only if the floor
exceeds it. Require both interval translates by 2n and 4n to miss the
original. The matrix check estimates unitarity numerically.

The finite panel includes real and complex blocks, point turns, tails and
invalid controls. Reflections of norm change 2 use a tapered quarter-cycle
carrier filtered by P+aH. Their scaled operator defects m^2 times defect
flatten near 13.7 and 9.45 for a=.6 and .8 through m=4096. This numerical
scaling check supplies neither a proof nor a native scattering mechanism.
