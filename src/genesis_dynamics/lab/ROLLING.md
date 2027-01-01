# Rolling square • architecture discovery

From tools/atlas_tools run `python -B -O -X utf8 -m geodesic --architectures` to repeat search and validation. In the lab open Discover, then Search architectures or Validate motion. Save evidence exports the raw results. Select the direct rolling world and compare Balanced (still), East and West at the same winding. Reset after each change. The wiring fingerprint stays fixed.

## What changed

The original square cannot enter an exactly silent site. Its update requires local memory there. Here both channels receive signed cubic interactions across squares. They use the usual gain 11/32, leak 1/2, soft threshold 2⁻²⁰ and multiplicity 8. The reference engine labels multiple species relaxed. Each direct receiver has 52 distinct terms. The same rule acts at every site of a periodic square lattice. Each monomial comes with every rotated and reflected copy. The channel pair commutes with J(x,y) = (−y,x). The solver receives neither a heading nor a clock.

The first exploratory synthesis targeted a translated output. The repeatable forward search in architecture.py uses a restricted family informed by that work. It builds signed subsets of cubic symmetry orbits, splitting receivers inside and immediately outside a 2×2 patch. It requires a balanced resting clock, a single component amplitude, two reinforcing terms per live output coordinate and cancellation on zeros. It screens for overlapping squares with two retained and two newly occupied sites. This selects cardinal motion at unit speed. The sign and direction of displacement are measured from each output. Symmetry reuse and deduplication by image mean this is not a census of all possible wirings.

## Reconstruct the witness

Read sites clockwise from top left. Multiply these vectors by a ≈ 0.8835465099212567.

* Still S = [(1,0), (0,1), (−1,0), (0,−1)]
* East M = [(1,1), (−1,0), (−1,0), (1,−1)]

The amplitude solves a = 16a³/(16/11 + 16a³) − 2⁻²⁰. Use `architecture.certificate(architecture.ROLLER)` for the signed terms and integer signal and load coefficients. On these inputs the direct update yields JS and an eastward translation of JM respectively. Translation and J commute with the update, giving a four-tick clock in the moving frame. Spatial symmetries supply the other headings and either winding. Winding sums principal phase increments around the active square in image coordinates. A silent or antipodal contour is undefined.

## Evidence and limits

* The search screened 70 positive winding classes modulo global quarter turns. Eight oriented hits reduce to two retained rules differing by overall output sign. On the pinned rule, 1,024 compass configurations modulo quarter turns gave eight moving and two stationary one-step relative quarter-turn matches. All ten had unit absolute winding. Deleting either initial channel on the positive still or east seed led to extinction within twelve ticks.
* Validation checked 40 clean trajectories through 256 ticks each across sizes 11 and 12, five headings including rest, two winding signs and two architectures. It also compares one step against rational arithmetic and float32. Only the direct case advances each tick.
* The four-channel variant applies B′ = F(A), A′ = G(B) with a local cubic filter G, synchronized initial phases and two interleaved streams. The primary square moves every second tick and turns fully in eight. The relay can occupy other sites. This is an architectural delay.
* For each rule and each of Still and East, 24 independent initial perturbations at each of seven scales test return within 1e−8 in every coordinate at tick 64. Direct East matched 24/24 at ±1e−7 and 0/24 at ±1e−6. Filtered East matched 24/24 at ±0.1, while filtered Still matched 0/24 there. The test does not inject ongoing noise.
* These are prepared relative orbits. The tests leave open spontaneous formation, stability under repeated disturbances, global charge conservation and whether winding is necessary outside this alphabet. The channel deletions disrupt both amplitude and phase. They do not isolate the causal role of the clock.
