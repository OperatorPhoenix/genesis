"""Comprehensive 10-family unit, obstruction, C14 v3, C15, B4 & Axis-10 tests (0 bare asserts)."""

from __future__ import annotations

from fractions import Fraction
import sys
import unittest

import numpy as np

import genesis_dynamics as genesis
from genesis_dynamics import (
    admit_f64_vector,
    admit_real_vector,
    audit_ol2,
    check_c15_consistency,
    check_common_world_claim,
    emit_all_certificates,
    load_theorem_index,
    run_all_experiments,
    run_astra_traveling_cell,
    run_carry12_conservation,
    run_multibody_records_and_merger,
    run_obstruction_suite,
    run_polarization_and_symmetry_wall,
    run_rolling_square_clock,
    run_sign_fabric_plane,
    run_streams_and_binding_screen,
    run_tail_cones_and_settling,
    run_pass4_frontier_companion,
    run_trial19424_agreement,
    run_trial19424_quotient,
    shrink_tau_exact,
    step_exact,
    step_f64,
    verify_certificate,
)


class GenesisCoreTests(unittest.TestCase):
    def test_zero_torch_and_version(self) -> None:
        self.assertNotIn("torch", sys.modules)
        self.assertEqual(genesis.__version__, "0.1.4")

    def test_substrate_exact_and_f64_parity(self) -> None:
        rows = [[(1, 8, (0, 0)), (0, 2, (1,))], [(1, 6, (0, 1))]]
        z = [Fraction(3, 4), Fraction(1, 2)]
        exact = step_exact(rows, z)
        f64 = step_f64(rows, [float(v) for v in z])
        for a, b in zip(exact, f64, strict=True):
            self.assertLess(abs(float(a) - float(b)), 1e-15)
            self.assertLess(abs(a), 1)
        self.assertEqual(shrink_tau_exact(Fraction(0, 1)), Fraction(0, 1))

    def test_b4_admission_and_ol2_refusals(self) -> None:
        rows = [[(1, 4, (0,))]]
        with self.assertRaises(TypeError):
            step_exact(rows, [True])
        with self.assertRaises(TypeError):
            step_f64(rows, np.array([True], dtype=np.bool_))
        with self.assertRaises(TypeError):
            step_f64(rows, [0.5], g=True)
        with self.assertRaises(TypeError):
            step_f64(rows, [0.5], g_l=True)
        with self.assertRaises(TypeError):
            step_f64(rows, [0.5], tau=True)
        with self.assertRaises(ValueError):
            admit_real_vector([])
        with self.assertRaises(ValueError):
            admit_f64_vector([])
        with self.assertRaises(ValueError):
            step_f64(rows, [float("nan")])
        with self.assertRaises(ValueError):
            step_f64(rows, [float("inf")])
        with self.assertRaises(ValueError):
            step_f64(rows, np.zeros((1, 1)))
        with self.assertRaises(ValueError):
            audit_ol2(1, [[(1, 5, (0,)), (-1, 4, (0,))]])
        with self.assertRaises(ValueError):
            audit_ol2(65, [[(1, 1, (i,)) for i in range(65)]] + [[] for _ in range(64)])

    def test_f01_carry12(self) -> None:
        res = run_carry12_conservation(n_sites=37, ticks=8)
        self.assertEqual(res["pedestal_load_eq"], "10")
        self.assertEqual(res["impulse_E"], "41/20000")
        self.assertEqual(res["impulse_P"], "9/20000")
        self.assertTrue(res["norm_exact_conserved"])
        self.assertTrue(res["centroid_advance_equals_P"])
        self.assertTrue(res["off_pedestal_conservation_broken"])

    def test_f02_astra_cell(self) -> None:
        res = run_astra_traveling_cell(n_sites=8, ticks=12)
        self.assertTrue(res["rightward_velocity_all_plus1"])
        self.assertTrue(res["reflected_velocity_all_minus1"])
        self.assertTrue(res["exact_backward_cancellation"])
        with self.assertRaises(ValueError):
            run_astra_traveling_cell(n_sites=2, ticks=4)

    def test_f03_rolling_square(self) -> None:
        res = run_rolling_square_clock(n=12, ticks=16)
        self.assertTrue(res["same_wiring_coexistence"])
        self.assertLess(res["rest_period4_err"], 1e-12)
        self.assertIsNotNone(res["channel_deletion_extinct_tick"])

    def test_f04_trial19424(self) -> None:
        res = run_trial19424_quotient(drift_ticks=1031)
        self.assertEqual(res["recurrent_masks"], 136)
        self.assertEqual(res["n_cycles"], 20)
        self.assertEqual(res["word_sizes_1_to_7"], [3, 5, 9, 17, 33, 65, 65])
        self.assertEqual(res["word_ambiguous_1_to_7"], [2, 4, 8, 16, 32, 0, 0])
        self.assertEqual(res["word5_total"], 33)
        self.assertEqual(res["word5_ambiguous_count"], 32)
        self.assertEqual(res["word6_total"], 65)
        self.assertEqual(res["word6_ambiguous_count"], 0)
        self.assertTrue(res["amplitude_trapped_in_049_to_1"])
        self.assertTrue(res["swap_amplitude_5tick_in_049_to_1"])
        self.assertEqual(res["blind_6step_scored"], 6130)
        self.assertEqual(res["blind_6step_failures"], 0)
        self.assertEqual(res["flank_drifts_after_t5"], {"pulse": 54, "negative": -342, "none": 0})
        self.assertTrue(res["flank_drifts_n129_match"])

    def test_f04b_trial19424_one_encounter_agreement(self) -> None:
        res = run_trial19424_agreement(full_48=False)
        self.assertTrue(res["all_three_sources_agree"])
        self.assertTrue(res["causal_isolation_left_digest_invariant"])
        self.assertTrue(res["crossed_receiver_deletion_changes_right_digest"])
        with self.assertRaises(TypeError):
            run_trial19424_agreement(full_48=1)

    def test_pass4_optional_frontier_companion(self) -> None:
        comp = run_pass4_frontier_companion()
        self.assertFalse(comp["lean_formalized"])
        triad = comp["signed_triad_4node_ol1"]
        self.assertTrue(triad["ol2_valid"])
        self.assertTrue(triad["blank_exact_zero"])
        self.assertTrue(triad["self_edge_amplification_ratio_gt_4000"])
        shell = comp["shifted_port_shell_velocity_ambiguity"]
        self.assertEqual(shell["complex_rank"], 16)
        self.assertTrue(shell["invisible_velocity_moment_dim_3_verified"])
        # Axis-10 guard: frontier companion world IDs are unknown/unwitnessed against core W01..W15 and each other
        self.assertEqual(
            check_common_world_claim("exact_pedestal_N_E_P_conservation", triad["world_id"])["status"],
            "unwitnessed_cross_world_conflation_refused",
        )
        self.assertEqual(
            check_common_world_claim(triad["world_id"], shell["world_id"])["status"],
            "unwitnessed_cross_world_conflation_refused",
        )

    def test_f05_five_obstructions(self) -> None:
        obs = run_obstruction_suite()
        self.assertTrue(obs["OBS01_resonance"]["all_three_bracketed"])
        self.assertTrue(obs["OBS02_two_gain_recoil"]["obstructs_nonflat_Q"])
        self.assertTrue(obs["OBS03_passive_scattering"]["all_nonzero_responses_strictly_increase_E"])
        self.assertTrue(obs["OBS03_passive_scattering"]["spectator_flip_allows_negative_delta_E"])
        self.assertTrue(obs["OBS04_survivor_44176"]["odd_kernel_zero_only"])
        self.assertTrue(obs["OBS05_source_blindness"]["energies_strictly_distinct"])

    def test_f06_sign_fabric_2d_plane(self) -> None:
        res = run_sign_fabric_plane(size=16, generations=4)
        self.assertTrue(res["all_32_rows_magnitude_16"])
        self.assertTrue(res["period8_background_invariant"])
        self.assertTrue(res["plane_2d_product_step_exact"])
        self.assertTrue(res["off_shell_breaks_uniform_shell"])

    def test_f07_multibody_records_and_merger(self) -> None:
        res = run_multibody_records_and_merger()
        self.assertTrue(res["storage_17_238_oscillation"])
        self.assertLess(res["disjoint_two_body_superposition_err"], 1e-14)
        self.assertTrue(res["merger_distinct_through_t2"])
        self.assertTrue(res["merger_exact_state_identical_at_t3"])
        self.assertTrue(res["merger_nonzero_at_t3"])

    def test_f08_streams_and_binding_screen(self) -> None:
        res = run_streams_and_binding_screen()
        self.assertTrue(res["all_extremal_streams_nonneg"])
        self.assertTrue(res["drift_origin_invariant"])
        self.assertTrue(res["bound_return_zero_sum"])
        self.assertTrue(res["unbound_trajectory_rejected"])

    def test_f09_tail_cones_and_settling(self) -> None:
        res = run_tail_cones_and_settling()
        self.assertTrue(res["tail_gap_identity"])
        self.assertTrue(res["escape_launch_admitted"])
        self.assertTrue(res["escape_launch_over_refused"])
        self.assertTrue(res["turn_floor_h_in_band"])
        self.assertTrue(res["turn_floor_unit_exact"])

    def test_f10_polarization_and_symmetry_wall(self) -> None:
        res = run_polarization_and_symmetry_wall()
        self.assertTrue(res["affine_ratio_invariant"])
        self.assertTrue(res["nonuniform_shift_changes_I"])
        self.assertTrue(res["symmetry_wall_exceeds_64_at_m65"])
        self.assertTrue(res["symmetry_boundary_fits_64_at_m64"])

    def test_b3_index_hygiene_and_14_c14v3_certificates(self) -> None:
        idx = load_theorem_index()
        self.assertEqual(idx["module_count"], 82)
        self.assertGreater(idx["primary_theorem_count"], 800)
        required_b3 = {
            "public_fqn", "module", "kind", "is_compiler_auxiliary", "authorship",
            "axioms", "extent", "stable_id", "package_ownership", "mathematical_extent",
            "quantitative_non_vacuity", "source_provenance", "compiler_or_tactic_generation",
            "scientific_role", "type_ast_sha256",
        }
        for entry in idx["declarations"]:
            self.assertTrue(required_b3.issubset(entry.keys()))
            fqn = entry["public_fqn"]
            if "._simp_" in fqn or "._proof_" in fqn or fqn.endswith(".eq_1"):
                self.assertTrue(entry["is_compiler_auxiliary"], f"Aux not marked: {fqn}")

        certs = emit_all_certificates()
        self.assertEqual(len(certs), 20)
        for cert in certs:
            res = verify_certificate(cert)
            self.assertTrue(res["ok"], f"Failed cert {cert['cert_id']}: {res}")
        self.assertEqual(certs[0]["certificate_status"], "conditional")
        self.assertEqual(certs[3]["certificate_status"], "exact")
        # Tamper rejections
        self.assertFalse(verify_certificate(dict(certs[0], theorem_fqn="Genesis.Fake.nope"))["ok"])
        self.assertFalse(verify_certificate(dict(certs[0], emitted={"impulse_E": "999/1"}))["ok"])
        self.assertFalse(verify_certificate(dict(certs[0], premises=[{"name": "forged", "status": "verified", "evidence": "?"}]))["ok"])
        self.assertFalse(verify_certificate(dict(certs[0], domain_interpretation_obligations=["Universal GR."]))["ok"])
        self.assertFalse(verify_certificate(dict(certs[0], constants_correspondence={"g": "999/1"}))["ok"])
        # Re-hashed contradictory status forgery
        from genesis_dynamics.certificates import _digest_payload
        bad = dict(certs[0], certificate_status="exact")
        proj = {k: bad[k] for k in (
            "schema_version", "cert_id", "world_id", "theorem_fqn", "proposition_id",
            "verdict_ok", "certificate_status", "premises", "constants_correspondence",
            "emitted", "domain_interpretation_obligations",
        )}
        d = _digest_payload(proj)
        bad["decision_projection_sha256"] = d
        bad["receipt_sha256"] = d
        self.assertFalse(verify_certificate(bad)["ok"])

    def test_c15_and_axis10_common_world_guard(self) -> None:
        c15 = check_c15_consistency()
        self.assertTrue(c15["ok"], f"C15 failed: {c15}")
        self.assertEqual(c15["n_certificates"], 20)
        self.assertEqual(len(run_all_experiments()), 10)
        self.assertEqual(check_common_world_claim("standing_clock", "traveling_clock_4_headings")["status"], "joint_witnessed")
        self.assertEqual(check_common_world_claim("4flip_translating_squares", "period8_rectangle_conserved_total")["status"], "formally_obstructed")
        self.assertEqual(check_common_world_claim("rigid_mutual_attraction", "exact_pedestal_N_E_P_conservation")["status"], "unwitnessed_cross_world_conflation_refused")



    def test_12_lean_companion_check_suites_and_frontier_ledger(self) -> None:
        self.assertEqual(len(genesis.ALL_CHECK_SUITES), 12)
        # Execute fast representative Lean-companion check suites in unit test, and verify all 12 import cleanly
        rep = genesis.run_lean_companion_checks(("check_square", "check_prediction", "check_obstructions"))
        self.assertTrue(rep["ok"])
        self.assertEqual(rep["suites_executed"], 3)
        for s_name in genesis.ALL_CHECK_SUITES:
            __import__(f"genesis_dynamics.checks.{s_name}")

        f_sum = genesis.frontier_ledger_summary()
        self.assertFalse(f_sum["lean_formalized"])
        self.assertGreaterEqual(f_sum["study_family_count"], 137)
        self.assertGreaterEqual(f_sum["scope_case_count"], 521)
        charge_rows = genesis.query_frontier_scope(study_id="chargelift")
        self.assertEqual(len(charge_rows), 4)
        self.assertTrue(all(r["lean_formalized"] is False for r in charge_rows))


if __name__ == "__main__":
    unittest.main()
