# genesis (`genesis-dynamics`)

**Emergent localized objects, internal clocks, exact pedestal conservation, machine-checked conservation obstructions, and an offline interactive physics laboratory on uniform local hypergraph rules.**

`genesis` (distributed on PyPI as `genesis-dynamics`, imported as `import genesis_dynamics as genesis`) studies when persistent localized objects, internal clocks, multi-speed motion, and exact energy-momentum conservation emerge from a uniform, memoryless local update rule with zero built-in particles or hidden controllers. It pairs an `82`-module Lean 4 proof library (`Genesis`, zero excluded modules) with a portable Python laboratory, `12` standalone Lean-companion check suites, an offline browser physics viewer, and `521` scoped encounter boundaries to verify where effective laws hold and prove where conservation, recoil, passive scattering, collision charges, and coarse observers break.

> World-recipe tables, formal obstruction IDs, CLI subcommands, interactive laboratory flags, and Lean 4 theorem anchors live in [REFERENCE.md](REFERENCE.md).

## Why Clean Trajectories Are Not Physical Laws

In discrete physics and cellular automata, regular trajectories can hide fragile basins or algebraic obstructions. `genesis` pairs each positive emergent phenomenon with the boundary where it fails:

| Emergent behavior on a fixed uniform rule | Exact quantitative regime | Where the effective law breaks |
| :--- | :--- | :--- |
| Blind motion prediction on Trial 19424 (`136` recurrent patterns, `20` cycles) | Watching **5 steps** leaves **`32 / 33`** histories ambiguous; **6 steps** resolve **`0 / 65`** (`0 / 6,130` errors) | Holds only while isolated: motionless patterns `#17` and `#238` diverge on contact, and distinct pairs merge at tick `3` |
| Standing and traveling 4-tick clocks on one 52-term 2D cubic wiring (`ROLLER`) | Same $D_4$-equivariant rule hosts zero-drift standing clocks and unit-speed traveling clocks (`1` site/tick) | Deleting 1 channel extinguishes the traveler in `12` ticks; direct perturbations fail at `±10^-6` (buffered relay widens traveling recovery to `±0.1`) |
| Exact nonlinear wave norm, energy & momentum conservation (`Carry12`) | Uniform positive background pedestal gives exact `E = 41/20000`, `P = 9/20000`, `v = 9/41` forever (`N <= 1/100`) | Shifting one background site by `+1/50` breaks conservation on **tick `1`**; a real resonance root blocks local off-background conservation |
| Local power-and-field observation on a 21-register medium | Unmodulated uniform and striped waves share identical local power and field forever | Adding a matched `1e-7` cosine modulation drives **`> 2,000×`** field-spread divergence by tick `2,048` |

## Quickstart

```bash
pip install genesis-dynamics
```

```python
import genesis_dynamics as genesis

# 1. Trial 19424: 32/33 five-step ambiguity vs. 0/65 six-step closure & 0/6,130 blind errors
q = genesis.run_trial19424_quotient()
print("19424 5-step vs 6-step ambiguous:",
      f"{q['word5_ambiguous_count']}/{q['word5_total']}",
      "vs", f"{q['word6_ambiguous_count']}/{q['word6_total']}",
      "| blind errors:", f"{q['blind_6step_failures']}/{q['blind_6step_scored']}")

# 2. Exact pedestal conservation (E, P, v=9/41) + tick-1 breakdown off pedestal
c12 = genesis.run_carry12_conservation()
print("Carry12 E/P/v:", c12["impulse_E"], c12["impulse_P"], c12["impulse_velocity_P_over_E"],
      "| off-pedestal broken:", c12["off_pedestal_conservation_broken"])

# 3. Interactive physics laboratory Universe API (or launch browser UI via `genesis-dynamics lab --open`)
world = genesis.lab.Universe(world="square", direction=-1)
world.advance(4)
print("Rolling square winding:", genesis.lab.measure("square", world.z))
```

## Proof Tiers and Open Frontiers

`genesis` separates its claims into four distinct tiers. In Lean 4 (`Genesis`, `82` compiled modules, `1,025` primary theorems, zero `sorry`, standard axioms), the library proves finite/discrete sign laws, instantaneous target confinement, exact pedestal conservation, full $D_4$ dihedral frame equivariance, shared-receiver pooling vs. mixed-monomial splits, guarded forward grid rounding, local light-cone CHSH transcript ceilings, and seven obstruction families. Continuous-amplitude bridge theorems establish when the full nonlinear real-valued rule tracks those discrete and linear regimes.

Every autonomous run uses zero external drive after `t = 0`. Even so, the clocks, flanked drift cores, and conserved pedestals start from prepared initial configurations: `0 / 64` random starts reach the conserved pedestal spontaneously, and exterior-only drift steering fails `0 / 84` trials. Mechanisms established under separate wirings are never combined into a single-universe claim without a joint witness on one fixed rule. Spontaneous nucleation from noise, unified single-rule synthesis, and the `521` scoped encounter-study boundaries (`genesis-dynamics frontier-ledger`, tagged `lean_formalized: False`) remain active research.

## Shared Substrate Across the Collection

Every world here runs on the local saturating multilinear hypergraph law used for clockless digital circuits, biochemical networks, and distributed consensus elsewhere in the collection. The conservation obstructions, history-erasing mergers, and coarse-observer blind spots proved in `genesis` mark general boundaries whenever bounded local dynamics are compressed into macroscopic laws.

| Resource | Link |
| :--- | :--- |
| Companion Manuscript (`P08`) | *Emergent Localized Matter, Effective Physical Laws, and Formal Conservation Obstructions on Saturating Hypergraph Substrates* in [open-library](https://github.com/OperatorPhoenix/open-library) |
| Related Repositories | [arche-dynamics](https://github.com/OperatorPhoenix/arche-dynamics) · [theia](https://github.com/OperatorPhoenix/theia) · [physis](https://github.com/OperatorPhoenix/physis) |
| Technical Specification & License | [REFERENCE.md](REFERENCE.md) · `MITNC-1.1` (`LicenseRef-MITNC-1.1`, `LICENSE`); citation in `CITATION.cff` |
