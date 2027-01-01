# What predicts the next encounter?

## Reproduction and queries

From `tools/atlas_tools`, use the pinned GENESIS runtime. The following commands rebuild the second-encounter receipts, evaluate claims and run regressions.

```powershell
python -B -O -m geodesic.encounter_studies.nextscan
python -B -O -m geodesic.encounter_studies.second
python -B -O -m geodesic.encounter_studies.predict
python -B -O -m geodesic.encounter_studies.phasecheck
python -B -O -m geodesic.encounter_studies.constraints --save
python -B -O -m unittest geodesic.encounter_studies.test_constraints
```

The lab's local natural directory holds JSON receipts named for each module plus `second_decimal.json`. The live regression also expects the earlier `mutual`, `middle` and `overtake` receipts. Rebuild those via modules of the same names with their original local Theory inputs available. Missing evidence remains visible to the evaluator. Release installations need not contain these research inputs.

Pass `--query` a JSON string like the following. Programmatic users can supply their own facts via `evaluate(Scope(...), claims, facts)`. Each fact has an id, scope object, key and value. A literal star in a query dimension explicitly widens it. Multiple predictions all owe evidence. Conflict takes precedence over missing evidence. Survival means all applicable observations agree. A finite necessity check needs a nonempty surviving class and conflicting witnesses against every listed alternative lacking the property. A missing alternative prevents exclusion. The list itself must be justified by the caller.

```json
{"scope":{"rule":"bare19424","preparation":"second grid","observable":"exact sign histories","horizon":"80","grade":"binary64"},"claims":{"mask":true}}
```

The saved inventory retains source receipt hashes, observations, matched and excluded witnesses. Scope checks cover pinned displacement in 103992, biased launch in row 19, head-on extinction and equal-power substitution in 3210, and the rational rank of the surviving 44176 equations. No propagation across rules, untested reservoirs, launch versus established approach or arithmetic grades is implicit. These are finite witness checks. No constraints enter a time step.

## Experiment

Bare 19424 on a supplied periodic 960-site line with zero background. Use masks 38/140 at 350/353 and the four amplitude corners in {0.880,0.881} × {0.800,0.801}. Two additional histories (0.8803,0.8007) and (0.8808,0.8002) were withheld from the pilot. An independent 177 begins at 351 at equilibrium amplitude. The pilot transplants t199 values for a local screen of 38 negative-drift phases at two gaps. Maximum and minimum measured spreads select 133 and 13. Additional controls include two stationary partners absent from the pilot. Diagnostics and resolution choices are exploratory.

Each validation partner is present at initialization. Backtracking its free phase places it at a prescribed separation from anchor 550 at t199. Through that tick the combined run must equal the disjoint sum bit for bit. The outgoing 177 has six recent +1 displacements. No residue survives outside the two original outgoing pairs. The distant 27 and the local encounter must also factor exactly for the following 80 ticks. The local observer sees the two participants' positions, signs and optionally amplitudes. It has no access to preparation labels. Time below starts at 199. A generation here is one bare update.

| Partner | Gap | First nonlinear residual | First local vacuum | Occupied sites at +80 |
|---|---:|---:|---:|---:|
| 133 | 3 | 1 | 31 | 0 |
| 13 | 3 | 1 | 2 | 0 |
| 228 | 3 | 1 | 2 | 0 |
| 125 | 4 | 2 | — | 6 |
| 7 | 3 | 1 | 12 | 0 |
| 17 | 3 | 1 | — | 6 |

Six occupied sites remain unclassified. The local sign movie determines support, extinction, sign motion and debris locations on this horizon. Replacing each nonzero input magnitude with the common equilibrium and replaying the local law matched every sign in all 42 movies. Free superposition misses the encounter. This is a test of sufficiency for a fixed simulator and roster, with no fitted parameters.

For partner 133, the four original inputs round identically at nine decimal places. At +28, coordinate 568 channel 1 spans 1.2476 × 10⁻⁸. The two additional histories alone span 6.2264 × 10⁻⁹ over their movies. Any deterministic prediction from a common rounded reading incurs at least half the output diameter in worst-case absolute error. The nine-place representation thus fails a 10⁻⁹ requirement even on the two additional histories. This splits analog predictions without changing survival. The physical accessibility of differences at this scale remains open.

Within the seven tested representatives (mask only or rounding each channel to 8, 9, 10, 11, 12, 14 decimal places before replay), only 11, 12 and 14 pass the 10⁻⁹ maximum trajectory error criterion. Other readouts might encode the distinction more efficiently. The 80-digit sparse CSR cross-check covers all 36 generated histories with partners, comparing occupancy counts at each step and the pilot peak coordinate per partner. No inference of exact real erasure follows from floating-point equality.

## Independent phase challenge

The extra phasecheck command uses Theory's local geodesic_second pairs.json roster. Probe magnitude starts at 0.88. Recompute all 136 phase and gap placements backward against the motion table and replay the local encounters from tick 199 with four products and a free clone. All five histories give identical sign movies within each placement. Of the 136 placements, 131 reach local vacuum and five leave one traveling pair through +230. The sign comparison ends at local extinction or +230. These are finite native checks on supplied cases.

For masks 17 and 238 with one empty site, also run all five preparations jointly from tick zero on 1,280 sites. The fresh probe at relative position 202 starts with mask 238 or 17 respectively. Verify disjoint superposition through 199 and equality to the local replay thereafter. Both probes have zero displacement over six shifts and occupy identical sites. Their phases at contact are opposite. Mask 17 leaves a rightward 78 at +230, while 238 goes extinct at +11. A prediction from positions and shifts alone must fail on this pair. A phase-sensitive distinction is needed. This does not prove that the whole sign mask is minimal.

A useful next comparison would fix a local detector before exposing any new histories and test whether its autonomous response changes at this signal scale. Keep the analog split, the sign-level null and the limits of an observer's sensitivity separate.

## Early write and destructive read

From tools/atlas_tools run these before rebuilding the constraint inventory.

```
python -B -O -m geodesic.encounter_studies.record
python -B -O -m geodesic.encounter_studies.record_checks
python -B -O -m geodesic.encounter_studies.constraints --save
python -B -O -m unittest geodesic.encounter_studies.test_constraints
```

Bare 19424, binary64, unedited after launch. Use 38 at 0 and 140 at 3
with (.880,.881) × (.800,.801) in lexicographic order. Supply 17 at 8
with .42075 or independently at 10 with .40729. Mask 78 at 452 at tick
450 reports 0011 or 0101 respectively. Mask checks require all eight
magnitudes above .5. The left 27 is present in every case.

At launch also supply 17 at 455 and optionally 27 at 458+T, both .88.
The storage and writer isolates sum exactly through tick 450. From
461 through 562 the region x≥390 without a reader equals the storage
isolate if no pulse arrived and vacuum otherwise. The reader isolate
adds exactly through T (501 and 521 tested). From T+11 through T+41
that region matches the free reader if a pulse arrived and vacuum
otherwise. Reading destroys occupied storage. Endpoints retain hashes.

The shorter independent controls score 78 at t+2 every tick 100–120.
Writer amplitude offsets ±1e−7, ±1e−6 and ±1e−5 preserve both tables
at those samples. −1e−4 gives all ones and +1e−4 all zeros. Replacing
17 by 238, shifting it one site either way or omitting any one of the
three launch pairs gives no matching pulse. Other surviving sites are
retained in the receipt. These are prepared early interactions on two
copies. Late exposure at 202, continuous robustness, indefinite retention
and spontaneous construction require separate evidence.

## Two agreeing records from one encounter

Run `python -B -O -m geodesic.encounter_studies.agreement` from tools/atlas_tools
before the inventory and tests above. The two low bits of receivers and reads
select left and right respectively. All choices enter at t0 on bare 19424.

Launch 38 at 0 (.88), and 140, 115 or 156 at 3 (.8). In isolation all three
return one site left per 19 ticks over four periods. 115 inverts 140 with the
same position history. 156 flips one bit and follows a different path.
Supply 7 at −401, 238 at 454, and optional readers 177 at −1004 and 27
at 1107, each .88. Use the absence of a receiver after writing as a one.

With both receivers, 140 clears them at 411 and 461. The other two cases
retain both until read or the end of observation. At 500 both records agree.
Readers reach their approaches at 600 and 650. Against empty storage both
continue. Against occupied storage the corresponding halves clear at 612
and 661. Omitted reads leave records undisturbed. The 48 runs cross all
four receiver subsets with all four read subsets and all three sources.
Each half's binary64 history digest through 700 is invariant to the opposite
equipment choices. This tests independent access to two copies of one bit.

Removing a receiver reverses the local reader result. With 140 the unabsorbed
pulse meets that reader directly and the half clears at 511 or 561. Otherwise
the reader passes freely. A passing reader alone is ambiguous without the
preparation. The apparatus is supplied, the read destructive, and the scope
ends before reader crossover. No statistical independence or infinite-time
claim follows from these replays.

## Selected comparison on a different rule

Run `python -B -O -m geodesic.encounter_studies.compatibility` from tools/atlas_tools
before rebuilding the inventory. On the 64-site fabric take bit i+32 of
18091043619130531113 as the negative sign of X at i. A generation is two
ticks. Replay with positive and separately randomized initial Y signs.
Toggle X at 0 for P and optionally one of +14 through +17 for D.
Across these ten histories the origin sign bit is 1 at g1 and g2.
At g7 sites −3 through 5 spell 100M111E1 with M=P and E=P XOR D.
At g8 sites −1 through 3 give (1−M), M, 1, (M OR E), E.
Site +1 at g9 and origin at g12 both report M=E. In separate interventions
flipping X there at g9 reverses the output. Flipping only Y leaves it unchanged.

With P=0 flip −4,3,12 instead, or with P=1 flip −7,−5,−1 instead.
Both give M=E=1−P and a positive equality decision. Among 88 other
single extra flips (both P, −24 through 24 excluding 0 and +14 through +17),
23 comparisons disagree with equality and 30 outputs differ from the
comparison. Those counts may overlap. This finite comparison depends on
context and cannot certify the true past from agreement alone.

## Repeated evaluation and a query control

Run `python -B -O -m geodesic.encounter_studies.consequence` before inventory
from tools/atlas_tools. Use the same fabric encoding with root 17205360001980041135.
Flip +3 for P, −20 for Z, +19 for Q. Tables clamp X signs at −1,+3
in order 00,01,10,11 on independent copies and read the origin two
generations later. The unedited histories run from g0 through g15.

In all eight histories the first table is 1101. At fixed Q,Z only the
origin sign varies with P at g2. For Q=0 the repeated input is (1,P).
At g10 the signs at −8,+5 are K=P XOR Z and 1−P respectively.
Flipping −8 alone exchanges g13 tables 0001 and 0010 while preserving
inputs. Flipping +5 alone reverses the second input while preserving
the table. Either flips the g15 answer Z. Both restore it. A g2 origin
flip alone also preserves this answer as the two effects cancel.

Q=1 preserves the g10 central nine signs 110100010 but produces input
(1,0), tables 1001 or 0110 and final K. Here flipping +5 can change
the table without changing the realized answer. These are finite
context effects. Reward, improvement and durable adaptation remain open.

## Operational reach on 3210

Run from tools/atlas_tools before inventory. The four commands use the same
compiled 3210 builder. The weak rotation calculation in access_reference
is explicitly separate.

```
python -B -O -m geodesic.encounter_studies.access_reference
python -B -O -m geodesic.encounter_studies.access
python -B -O -m geodesic.encounter_studies.access_ports
python -B -O -m geodesic.encounter_studies.access_grid
```

Distinguish three tests.

* An isolated ±.8 X3 pulse first reaches X3 at +7 on tick 28 and is
  gone on tick 48. Its four-tick-per-site timing describes that pulse.
* Launch mask 111 versus 103 at sites 0,1. Only X3 at 0 changes sign.
  Also run 111 for 320 ticks, recenter once and compare that profile with
  the same single sign reversed. In both cases the external decision
  X3(t,t) < −.5 distinguishes the negative launch from the positive one
  on every tick 16 through 1024. Minimum margin exceeds .16. The first
  absolute X3 difference above .5 at +1024 is on tick 1023, consistent
  with a pair initially extending to +1. The formed branch returns
  bitwise after 24 ticks translated by 24 sites in this binary64 run.
  The other branch dies. This is presence versus absence of a traveling
  profile. No embedded receiver or real-arithmetic stability is assumed.
* Every compiled term touches a site at distance at most one. Thus a
  compact support frontier into empty space can advance at most one
  site per tick on this unforced rule. The traveler attains that rate.
  But a term can also touch a site at distance two. In a uniform +.88
  background flipping X1 at 0 changes X3 at +2 after one tick from
  .493747 to .731045. Fraction step parity is checked to 1e−13.
  This attains the dependency radius once. Sustainable dense-medium
  access between rates one and two remains unresolved.

The grid retains failures. For all 128 two-site X3 pairs at the calibrated
magnitude, absolute X3 contrast above .5 on the right unit ray throughout
16..128 holds for four pairs (lower masks 103,113,134,144). A fixed negative
polarity detector is stricter. The 111 launch with independent ±5% uniform
multiplicative jitter passes that detector in 32/32 trials versus 0/32 for
uniform random two-site coordinates. Both signs run from each preparation.

Dense panels use 16 trials each. At tick 320, any-channel contrast above .5
somewhere beyond 80 sites occurs in 2 homogeneous, 4 fresh random-sign,
1 aged random-sign and 3 continuous random backgrounds. The largest radii
are 216,289,194,202 respectively. The aged runs evolve for 192 ticks before
the sign choice. Seven have zero X3 at the launch site and stay in the
denominator. None sustains the unit-ray test. These are periodic worlds
with no wrap of the difference cone. A paired difference can depend on
the whole initial context and alone does not supply a decoder.

The weak linear walk uses numerical eigenmodes, real staggered samples and
three-frame normalization. At a=.6 and q=.8 the transport and phase factors
are .880634 and .820117. The mode comparison supplies no 3210 mixing law.
