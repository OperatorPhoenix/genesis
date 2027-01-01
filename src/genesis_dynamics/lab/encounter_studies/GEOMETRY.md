# Which geometry was supplied?

Run from tools/atlas_tools with the existing pinned campaign available.

```
python -B -O -m geodesic.encounter_studies.geometry_scope
python -B -O -m geodesic.encounter_studies.contact_priors
python -B -O -m geodesic.encounter_studies.sparse_competition
python -B -O -m geodesic.encounter_studies.constraints --save
python -B -O -m unittest geodesic.encounter_studies.test_constraints
```

## Incidence and symmetry

The unit of the native cap is a wired incoming term, even if all factors
currently vanish. No diagnostic changes an update. On symmetric nonnegative
zero-diagonal matrices the default relationships.evolve has one squared
self term, a bridge and two denominator shunts per other vertex. Compiled
row length is 1+3(N−2). N=23 fits, N=24 fails, and the archived N=28
positive shunt case uses 79 terms. Among the dynamic verification sizes
12,24,48 only 12 fits. This concerns that expansion and its nonzero
coefficients. Static, fading and external deletion controls have different
semantics.

The archived source WTA uses one unary self and N−2 same-source competitors,
so N=65 fits and 66 fails. Each candidate reads its own source star only.
The row+column and positive bridge variants would each use 1+2(N−2)
terms with nonzero coefficients. The audit compiles only source WTA and
default closure. It checks every width against the canonical auditor,
then explicitly relaxes over-budget rows for matrix parity. Maximum
absolute discrepancy over zero, sparse and dense tests was below 7e−16.

If the fixed wiring respects all vertex permutations, fix the d labels
of one receiver. For a term carrying a proper nonempty subset of s of
the m=N−d outside labels, replacing one of them by an unused label
already gives 1+s(m−s) distinct supports including the original. The
diagnostic enumerates swaps for d=1,2 and s=1..6 (up to three pair
factors) at m=64,65. The floor exceeds 64 at N=66 for one receiver
label or 67 for two. This is an incidence test with equivariant factor
labels. It does not cover foreign-free terms, a full outside support,
unlabelled aggregate registers or a distribution of asymmetric graphs.
Theory and Lean own the general obstruction.

## Comparing priors

The archived Lane 7 random regular builder conditions on connectivity.
The clustered control permutes a circulant with steps 1 and 2. Its ring
geometry survives relabeling. The lift control supplies a base and a deck
group. None demonstrates spontaneous dimensionality. Source WTA can
select independent rows with exchangeable continuous initial weights,
but the candidate stars already exist and zero candidates cannot grow.

The new controls fix vertex zero before drawing 16 graphs per family and
size. No disconnected sample is discarded. Independent rows choose k
distinct other inputs. The reciprocal prior unions d independent uniform
perfect matchings, merging repeats. Both distributions commute with
relabeling. Each sampled graph has a contact/noncontact swap fixing zero
that changes its inputs. Native m=8 unary transmission from zero recovered
directed first-arrival distances at threshold .5 on all 80 N=256 graphs.
Other sizes use graph traversal only.

| Prior | Median forward radius for N=64,256,1024,4096 | Median vertices reached at 4096 |
|---|---|---:|
| Independent k=1 | 1,1,2,2 | 3.5 |
| Independent k=2 | 6,8.5,12,14 | 4096 |
| One matching | 1,1,1,1 | 2 |
| Two matchings | 18,77,376.5,1426 | 2852 |
| Three matchings | 7,9,12,14 | 4096 |

Independent k=1 has median weak radius 117.5 at 4096 and median weak
component size 3207.5. Treating those links as bidirectional would
misstate operational reach. Only input degree is bounded there. Reciprocal
degree two supplies cycles or isolated pairs by construction. Their linear
growth is a useful positive control without coordinates. Three matching
layers already give short paths in this sample.

## Can competition supply those contacts?

On the uncolored union of three matchings, assign one shared register per
undirected candidate. Use a unary m=4 self and m=5 shunts from incident
competitors at both ends, at most five terms total. Sample initial values
uniformly in [.15,.75]. At tick 512 all 48 graphs (16 each at N=128,
512,2048) have only pairs and isolates under strictly positive support.
Even combining consecutive independent outcomes as an external graph
diagnostic gives median largest components 35,64,85 with maxima 52,81,121.
No union feeds back into evolution. This test identifies missing coverage
as a candidate bottleneck. A local mechanism for repairing unmatched ends
while suppressing branches would need independent evidence. Neither
full matching coverage nor an interconnection of multiple channels has
been derived here.
