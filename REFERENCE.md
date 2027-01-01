# genesis (`genesis-dynamics`): Technical Reference

This specification documents the package coordinates, CLI and Python API surface, interactive physics laboratory (`genesis_dynamics.lab`), Lean-companion verification suites (`genesis_dynamics.checks`), world-recipe compatibility rules (`W01`–`W17`, Axis-10), seven formal obstruction walls (`OBS-01`–`OBS-07`), compiled Lean 4 theorem anchors (`Genesis.*`), and the `521`-case Encounter & Frontier Scope Ledger. For the human-facing overview, see [README.md](README.md).

---

## 1. Package & Build Coordinates

| Field | Exact Value |
| :--- | :--- |
| Repository | `https://github.com/OperatorPhoenix/genesis` |
| PyPI Distribution | `genesis-dynamics` (`v0.1.4`; collision-safe because bare `genesis` is taken on PyPI) |
| Python Import & CLI | `import genesis_dynamics as genesis` · CLI `genesis-dynamics` |
| Python Support & Runtime Flags | Python `>=3.10` (`3.10`–`3.12` matrix); `-I -B -O -X utf8`-safe on Python `3.10` (`-I -P -B -O -X utf8`-safe on Python `3.11+`), `numpy>=1.24` only (`0` PyTorch, `0` bare `assert` statements) |
| Lean 4 Package Root | `Genesis` (`Genesis.lean`, `leanprover/lean4:v4.32.1`, self-contained Mathlib-only) |
| Lean 4 Compilation Footprint | `82` compiled modules (`81` domain modules + `Genesis.Core.Substrate`, `0` excluded modules), `1,025` primary theorems (`977` `law` + `48` `point`), `1,771` primary declarations, `1,844` compiler auxiliaries, `3,615` indexed declarations; `0 sorry`; standard axioms `[Classical.choice, Quot.sound, propext]` |
| Laboratory & Verification Scope | `10` portable experiment families, `20` Semantic `C14` v3 premise-checked certificates (`GEN-C01`–`GEN-C20`), `12` standalone Lean-companion executable check suites, offline interactive browser/Python Physics Laboratory (`genesis_dynamics.lab`), `521`-case / `137`-study Frontier Scope Ledger (`lean_formalized: False`), `C15` consistency, strict `B4` admission, Axis-10 common-world guard |
| Licensing & Release Target | `MITNC-1.1` (`LicenseRef-MITNC-1.1`, `LICENSE`); target release `2027-01-01` |

### Canonical Substrate Constants & `OL2` Locality Budget

Every autonomous world runs with `u(t) = 0` after initial state preparation at `t = 0` under the saturating multilinear hypergraph update:
- Hyperedge gain `g = 11/32`, leak conductance `g_L = 1/2`, leak-to-gain ratio `a = g_L / g = 16/11`, quiet-zone deadzone `tau = 2^-20`.
- Signs `s_e in {-1, 0, +1}`; native `OL2` budget requires integer multiplicities `1 <= m_e <= 8`, arity `1 <= k <= 3`, incoming degree `deg_in <= 64`, and coalesced sorted-factor multiplicity `<= 8`.

### Build & Verification Commands

```bash
# Install from PyPI (collision-safe distribution name)
pip install genesis-dynamics

# Lean 4 kernel build (82 modules, 1,025 primary theorems, 0 sorry, standard axioms)
lake build Genesis --wfail

# Standalone CLI verification (add -P on Python 3.11+; omit -P on Python 3.10)
python -I -B -O -X utf8 -m genesis_dynamics self-check
python -I -B -O -X utf8 -m genesis_dynamics families
python -I -B -O -X utf8 -m genesis_dynamics obstructions
python -I -B -O -X utf8 -m genesis_dynamics certificates
python -I -B -O -X utf8 -m genesis_dynamics agreement
python -I -B -O -X utf8 -m genesis_dynamics compatibility
python -I -B -O -X utf8 -m genesis_dynamics lean-checks

# Query the 521-case / 137-study Frontier Scope Ledger (lean_formalized: False)
python -I -B -O -X utf8 -m genesis_dynamics frontier-ledger
python -I -B -O -X utf8 -m genesis_dynamics frontier-ledger --query chargelift

# Optional non-Lean reduced witnesses & offline interactive browser Physics Laboratory
python -I -B -O -X utf8 -m genesis_dynamics frontier-companion
python -I -B -O -X utf8 -m genesis_dynamics lab --port 8771 --open
```

---

## 2. Public CLI & Python API Reference

### CLI Subcommands (`genesis_dynamics.cli`)

| Subcommand | Behavior |
| :--- | :--- |
| `self-check` | Verifies `C15` public-interface consistency across all `20` certificates, runs all `10` portable experiment families, and verifies the `521`-case Frontier Scope Ledger. |
| `families` (`experiments`) | Executes `run_all_experiments()` across all `10` portable families and prints JSON receipts. |
| `obstructions` | Runs exact-`Fraction` witnesses for `OBS01_resonance`, `OBS02_two_gain_recoil`, `OBS03_passive_scattering`, `OBS04_survivor_44176`, and `OBS05_source_blindness`. |
| `certificates` | Emits and verifies all `20` Semantic `C14` v3 certificates (`GEN-C01`–`GEN-C20`). |
| `lean-checks` | Executes the `12` standalone Lean-companion executable check suites (`check_adapted`, `check_drift`, `check_encounter`, `check_fabric`, `check_many`, `check_obstructions`, `check_plane`, `check_prediction`, `check_profiles`, `check_rails`, `check_square`, `check_streams`; filterable via `--suite`). |
| `agreement` | Runs Trial 19424 single-encounter dual-copy agreement checks (`run_trial19424_agreement(full_48=False)`; pass `full_48=True` in Python for all `48` crossed runs). |
| `compatibility` | Outputs the Axis-10 world-recipe registry and cross-world compatibility matrix (`common_world_compatibility_matrix`). |
| `frontier-ledger` | Summarizes or filters (`--query <keyword>`) the `521` structured scope/non-claim boundaries across `137` SHA-256-pinned encounter-study families (`lean_formalized: False`). |
| `frontier-companion` | Runs separated non-Lean reduced witnesses (`run_pass4_frontier_companion`, `lean_formalized: False`, world IDs `W16`/`W17`, refused against `W01`–`W15`). |
| `lab` | Launches the offline loopback HTTP interactive physics laboratory (`--port 0 --open`, serving `/`, `/?rolling`, `/?momentum`, `/encounters.html`, and `/research.html` with `0` external network requests). |

### Public Python Exports (`import genesis_dynamics as genesis`)

| Module | Exports |
| :--- | :--- |
| `genesis_dynamics.substrate` | `CANONICAL_G`, `CANONICAL_G_L`, `CANONICAL_A`, `CANONICAL_TAU`, `shrink_tau_exact`, `step_exact`, `step_f64`, `admit_exact_scalar`, `admit_f64_vector`, `admit_real_vector`, `audit_ol2` |
| `genesis_dynamics.experiments` | `run_all_experiments`, `run_carry12_conservation`, `run_astra_traveling_cell`, `run_rolling_square_clock`, `run_trial19424_quotient`, `run_trial19424_agreement`, `run_multibody_records_and_merger`, `run_obstruction_suite`, `run_polarization_and_symmetry_wall`, `run_sign_fabric_plane`, `run_streams_and_binding_screen`, `run_tail_cones_and_settling`, `run_pass4_frontier_companion` |
| `genesis_dynamics.certificates` & `worlds` | `C14_SCHEMA_VERSION`, `emit_all_certificates` (`20` certificates), `verify_certificate`, `check_c15_consistency`, `load_theorem_index`, `WORLD_RECIPES`, `check_common_world_claim`, `common_world_compatibility_matrix` |
| `genesis_dynamics.checks` | `ALL_CHECK_SUITES` (`12` suites), `run_lean_companion_checks` |
| `genesis_dynamics.frontier_ledger` | `load_frontier_scope_ledger`, `frontier_ledger_summary`, `query_frontier_scope` |
| `genesis_dynamics.lab` | `Universe`, `Lab`, `WORLDS`, `measure`, `audit`, `architecture` (`ROLLER` 52-term search & certificate), `launch_server` |

---

## 3. Formal Obstructions (`OBS-01`–`OBS-07`), Four-Tier Boundary & Axis-10 Rules

### Seven Machine-Checked Formal Obstructions (`OBS-01`–`OBS-07`)

| ID | Obstruction | Compiled Lean 4 Anchors (`Genesis.*`) | Exact Failure Mechanism & Scope |
| :--- | :--- | :--- | :--- |
| `OBS-01` | Off-background local conservation | `ResonanceLaws.obstruction`, `JetLaws.tower`, `ReciprocalLaws.mixed` | Bracketed real Laurent root `r in (1, 2)` obstructs translation-invariant local quadratic+mixed Taylor conserved totals off uniform `Carry12`/`Medium21` backgrounds (`g in {0, 7, 8}`; checked to full column rank mod `1000003` across diameters `R = 0..6`). Nonlocal or non-Taylor invariants remain outside scope. |
| `OBS-02` | Two-gain additive recoil | `RecoilLaws.two_gain`, `RecoilLaws.cross` | No orientation-independent additive recoil correction preserves a quadratic form across two distinct medium gains (`u^2 != v^2`) without flattening the form and zeroing cross-site polar terms. |
| `OBS-03` | Single-turn flash & passive scattering | `FlashLaws.no_scalar`, `PassiveLaws.point` | Single-turn localized flash spans rank-2 `(Delta E, Delta P)` jumps (ruling out any rank-1 scalar intermediary). At critical spectator amplitude `w = (82/9) x`, every nonzero single-site center response `d` gives `Delta E = (41/50) |d|^2 > 0`, ruling out `E_after + E_rad = E_before` for any `E_rad >= 0`. |
| `OBS-04` | Signed collision charges | `SurvivorLaws.survivor_kernel`, `SurvivorLaws.odd_kernel` | Across `20` witnessed 2-in/2-out collisions in Trial 44176 (`W07`), the additive charge kernel is 1D constant, leaving `0` nontrivial reflection-odd charges. On the 2D sign fabric (`W11`), full rank `2,112` mod `1009` kills all period-8 rectangle totals. |
| `OBS-05` | Local power-and-field blindness | `SourceLaws.blind`, `PredictionLaws.obstruction`, `MergerLaws.same_contact` | Unmodulated uniform and `++--` striped waves in `Medium21` (`W09`) share equal local squared power and field forever, while matched `1e-7` cosine modulation drives `> 2,000x` field-spread divergence by tick `2,048`. Trial 19424 pairs `(3, 175)` and `(89, 108)` merge to exact state equality at tick `3`. |
| `OBS-06` | Static two-rail nodes & scattering floor | `NodeLaws.no_static`, `LinkLaws.rigid`, `ScatterBoundLaws.obstruction` | No finite-norm static density exists on the two-rail walk (forcing `W10`'s 16-tick breathing mode); parity chains are rigid; localized lossless linear scattering obeys `a b^2 ||U - 1|| <= 8 n^2 ||L V U - V||`. |
| `OBS-07` | Permutation-symmetry disconnection & walls | `SymmetryLaws.no_path`, `SymmetryLaws.sharp` | Under `deg_in <= 64`, vertex-permutation-equivariant wiring disconnects causally at all depths once `N >= 66` (`m >= 65` peers; exact threshold at `N = 65`). Campaign walls: `0/854` reflection-symmetric positive-cone single-species mobile packets (`W01`), and universal metric refraction falsified (`W02`, `W14`). |

### Four-Tier Scientific Boundary & Axis-10 Common-World Discipline

| Tier / Rule | What Belongs Here |
| :--- | :--- |
| Tier 1 (Lean 4 Proved Theorems) | `82` compiled `Genesis.*` modules (`1,025` primary theorems): instantaneous target confinement (`ol1Step_abs_lt_one`), exact dark rest, immobile 10-term baseline (`SquareLaws.no_recruitment`) vs. 52-term `ROLLER` coexistence (`MovingSquareLaws.coexistence`) and full $D_4$ dihedral spatial/compass winding equivariance (`SquareFrameLaws`), Trial 19424 136-mask sign quotient & 65-word 6-step closure (`DriftLaws.five_fail` vs. `six_predict`), `Carry12` pedestal conservation (`CarryLaws`/`CurrentLaws`/`VirialLaws`), shared-receiver pooling vs. mixed-monomial splits (`PoolingLaws`), guarded forward grid rounding (`PrecisionLaws`), quadrature odd-return lifts (`MutualLaws`), Schur partner & determinant sign transfer (`GrowthLaws`), bounded signed local light-cone CHSH budgets (`BellLaws`), and `OBS-01`–`OBS-07`. |
| Tier 2 (Nonlinear Continuous Bridges) | `DriftLaws.trapped` & `uniform_readout` (`a_site in [49/100, 1]`), `DriftLaws.swap_drift` / `swap_amplitude` (`a >= 88/100`), `CarryLaws.fixed` (`tau`-adjusted pedestal vs. `old_fails`) & `intertwine` (`N <= 1/100`). |
| Tier 3 (Empirical Surveys & Controls) | Perturbation basins (`W04` direct `±10^-7` [`24/24`] vs. `±10^-6` [`0/24`]; buffered East `±0.1` [`24/24`] vs. buffered Still [`0/24`]), `W06` E14 direct scattering (`45/45`) vs. `0/84` exterior-only steering failure, `W08` `0/64` spontaneous pedestal entry, `W09` `> 2,000x` cosine-modulated divergence, `W02` active-vacuum Yukawa molecule (`R* = 4.859`), `W10` 16-tick gap mode (`99.956%` power in `R = 8`). |
| Tier 4 (Open Frontiers & `521`-Case Scope Ledger) | Spontaneous nucleation from noise, exterior-only drift steering, nonlocal off-background invariants, unified single-rule synthesis, and `521` explicitly scoped encounter-study & linear-response boundaries across `137` pinned study families (`genesis.query_frontier_scope`, `frontier-companion`, `lean_formalized: False`). |
| Axis-10 Common-World Discipline | Every result carries its world recipe (`W01`–`W15`, plus isolated `W16`/`W17`). Mechanisms proved in separate recipes are never merged without a single-rule joint witness (`genesis.check_common_world_claim`). |

---

## 4. Compiled Lean 4 Theorem Anchors & Provenance

All FQNs below are validated verbatim against `public_theorem_index.json` (`Genesis`, `82` modules, `1,025` primary theorems, `0 sorry`, standard axioms `[Classical.choice, Quot.sound, propext]`):

| Family | Compiled Lean 4 Public FQNs (`Genesis.*`) |
| :--- | :--- |
| Core Substrate | `Genesis.Core.Substrate.ol1Step_abs_lt_one`, `Genesis.Core.Substrate.ol1Step_exactDarkRest_of_gatedTerms`, `Genesis.Core.Substrate.localLaw_lightCone` |
| 2D Clocks & Dihedral Frames (`W04`) | `Genesis.SquareLaws.no_recruitment`, `Genesis.SquareLaws.four_step_sign_cycle`, `Genesis.MovingSquareLaws.coexistence`, `Genesis.MovingSquareLaws.buffered_orbit`, `Genesis.SquareFrameLaws.isometry_equiv`, `Genesis.SquareFrameLaws.headings`, `Genesis.SquareFrameLaws.contour`, `Genesis.SquareFrameLaws.quarter_clock` |
| Trial 19424 (`W05`/`W06`) | `Genesis.DriftLaws.finite_certificate`, `Genesis.DriftLaws.trapped`, `Genesis.DriftLaws.uniform_readout`, `Genesis.DriftLaws.swap_drift`, `Genesis.DriftLaws.five_fail`, `Genesis.DriftLaws.six_predict`, `Genesis.MergerLaws.same_contact`, `Genesis.RecordLaws.retained` |
| Pedestal Conservation (`W08`) | `Genesis.CarryLaws.fixed`, `Genesis.CarryLaws.old_fails`, `Genesis.CarryLaws.intertwine`, `Genesis.CarryLaws.conserved`, `Genesis.CurrentLaws.invariant`, `Genesis.CurrentLaws.advance`, `Genesis.CurrentLaws.centroid`, `Genesis.VirialLaws.momentum_balance` |
| Receiver Pooling, Grid Precision, Quadrature & Bell Budgets | `Genesis.PoolingLaws.pool_split`, `Genesis.PoolingLaws.hidden_iff`, `Genesis.PoolingLaws.disjoint_cone`, `Genesis.PrecisionLaws.cubic`, `Genesis.PrecisionLaws.clip`, `Genesis.PrecisionLaws.propagate`, `Genesis.MutualLaws.paired`, `Genesis.MutualLaws.strict`, `Genesis.GrowthLaws.orientation`, `Genesis.GrowthLaws.partners`, `Genesis.BellLaws.local_bound`, `Genesis.BellLaws.finite_cone`, `Genesis.BellLaws.hidden_flip` |
| Polarization Retention (`W12`) | `Genesis.RetentionLaws.affine_ratio` |
| Formal Obstructions (`OBS-01`–`OBS-07`) | `Genesis.ResonanceLaws.obstruction`, `Genesis.JetLaws.tower`, `Genesis.ReciprocalLaws.mixed`, `Genesis.RecoilLaws.two_gain`, `Genesis.RecoilLaws.cross`, `Genesis.FlashLaws.no_scalar`, `Genesis.PassiveLaws.point`, `Genesis.SurvivorLaws.survivor_kernel`, `Genesis.SurvivorLaws.odd_kernel`, `Genesis.SourceLaws.blind`, `Genesis.PredictionLaws.obstruction`, `Genesis.NodeLaws.no_static`, `Genesis.LinkLaws.rigid`, `Genesis.ScatterBoundLaws.obstruction`, `Genesis.SymmetryLaws.no_path`, `Genesis.SymmetryLaws.sharp` |

**Manuscript Crosswalk & Provenance:** Companion manuscript `P08` (*Emergent Localized Matter, Effective Physical Laws, and Formal Conservation Obstructions on Saturating Hypergraph Substrates*). Phoenix directed the scientific architecture, questions, and falsification standards; formal Lean 4 proofs and reproducible software were co-developed with AI research agents and verified independently by the Lean 4 kernel (`0 sorry`, 3 standard axioms) and exact rational counterexamples.

### Citation and External Literature

Cite this repository via [`CITATION.cff`](CITATION.cff) (or GitHub's *Cite this repository* sidebar) as `Phoenix (2027), genesis, https://github.com/OperatorPhoenix/genesis`. Primary external literature engaged across this package and companion manuscript P08 includes Kemeny and Snell (1960/1976, ISBN `978-0-387-90192-3`), Minsky (1961, DOI `10.2307/1970290`), Cook (2004, DOI `10.25088/ComplexSystems.15.1.1`), Golubitsky and Stewart (2005, DOI `10.1142/9789812702067_0002`), Carandini and Heeger (2012, DOI `10.1038/nrn3136`), Hoel, Albantakis, and Tononi (2013, DOI `10.1073/pnas.1314922110`), and Hoel (2025, `arXiv:2503.13395`). Full bibliographic records and BibTeX templates live in [`open-library/REFERENCES.md`](https://github.com/OperatorPhoenix/open-library/blob/main/REFERENCES.md).

---

## 5. Extended Verification Recipes

```python
import genesis_dynamics as genesis

# 1. C15 public-interface consistency & all 20 Semantic C14 v3 certificates
c15 = genesis.check_c15_consistency()
certs = genesis.emit_all_certificates()
verdicts = [genesis.verify_certificate(c) for c in certs]
if not (c15["ok"] and len(verdicts) == 20 and all(v["ok"] for v in verdicts)):
    raise RuntimeError("GENESIS C14/C15 verification failed")

# 2. Trial 19424: 136 recurrent patterns (20 cycles), 32/33 5-step vs 0/65 6-step, 0/6,130 errors
q = genesis.run_trial19424_quotient()
if not (q["recurrent_masks"] == 136 and q["n_cycles"] == 20
        and q["word5_ambiguous_count"] == 32 and q["word5_total"] == 33
        and q["word6_ambiguous_count"] == 0 and q["word6_total"] == 65
        and q["blind_6step_failures"] == 0 and q["blind_6step_scored"] == 6130):
    raise RuntimeError(f"Unexpected Trial 19424 quotient result: {q}")

# 3. Representative Lean-companion check suites, interactive Lab Universe fork, and Frontier Scope Ledger
checks = genesis.run_lean_companion_checks(("check_square", "check_prediction"))
world = genesis.lab.Universe(world="square", direction=-1)
world.advance(2)
twin = world.fork()
world.advance(4)
twin.advance(4)
f_sum = genesis.frontier_ledger_summary()
if not (checks["ok"] and f_sum["scope_case_count"] >= 521):
    raise RuntimeError("Companion checks or frontier ledger failed")

print("Verified C14 certificates:", len(verdicts), "| Frontier scope cases:", f_sum["scope_case_count"])
```
