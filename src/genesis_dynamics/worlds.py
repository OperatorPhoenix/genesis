"""World-isolated recipe registry and Axis-10 Common-World Compatibility Guard.

Enforces the strict scientific rule: NEVER combine independently demonstrated
phenomena from different world recipes into a common-world claim without an
explicit single-rule joint witness.
"""

from __future__ import annotations

WORLD_RECIPES: dict[str, dict] = {
    "W01_TrackA_SingleSpecies": {
        "name": "Track A Canonical Single-Species (1D/2D)",
        "channels": 1,
        "mechanisms": ["persistent_static_spot", "period2_breather"],
        "obstructed": ["reflection_symmetric_mobility", "separated_attraction", "zero_vacuum_yukawa"],
    },
    "W02_TrackB_G2M1": {
        "name": "Track B Positive-Cone G2_M1 Active-Vacuum Attraction",
        "channels": 3,
        "mechanisms": ["active_vacuum_yukawa", "rigid_mutual_attraction", "bound_molecule_R4859"],
        "obstructed": ["universal_metric_refraction"],
    },
    "W03_Astra_TravelingCell": {
        "name": "Chiral-4 Four-Species Traveling Cell (J^2+I=0)",
        "channels": 4,
        "mechanisms": ["localized_traveling_packet", "internal_4tick_clock", "deadzone_O_tau_stability"],
        "obstructed": ["n2_ol2_violation", "internal_flip_commutation"],
    },
    "W04_RollingSquare": {
        "name": "Rolling Square 2D Cubic Clocks (ROLLER, 2-ch / 4-ch / 5-ch)",
        "channels": 2,
        "mechanisms": ["standing_clock", "traveling_clock_4_headings", "wound_phase_coexistence", "divisive_pooling_residual"],
        "obstructed": ["spontaneous_nucleation_unproven", "global_charge_conservation"],
    },
    "W05_Trial19424_4ch": {
        "name": "Trial 19424 Bare 4-Channel 1D Cubic Ring",
        "channels": 4,
        "mechanisms": ["selectable_drift_3_speeds", "exact_6step_blind_quotient", "autonomous_write_destructive_read", "two_agreeing_records"],
        "obstructed": ["5step_blind_forecast", "long_range_exterior_field"],
    },
    "W06_Trial19424_E14_7ch": {
        "name": "E14 7-Channel Extended Trial 19424 (Scalar Field + Radius-8 Shunt)",
        "channels": 7,
        "mechanisms": ["selectable_drift_3_speeds", "exterior_scalar_emission", "direct_gear_changing_scattering"],
        "obstructed": ["exterior_only_drift_steering", "equal_amplitude_history_preservation"],
    },
    "W07_Trial44176_4ch": {
        "name": "Trial 44176 Moving-Label Collision Ring",
        "channels": 4,
        "mechanisms": ["two_in_two_out_survivor_census"],
        "obstructed": ["reflection_odd_signed_charge"],
    },
    "W08_Carry12": {
        "name": "Carry12 12-Rail Positive-Pedestal Line",
        "channels": 12,
        "mechanisms": [
            "exact_pedestal_N_E_P_conservation",
            "exact_energy_centroid_advance",
            "blind_phase_interference",
            "extremal_positive_streams",
            "translation_invariant_binding_screen",
        ],
        "obstructed": ["off_background_local_conserved_total", "reciprocal_feedback_conservation"],
    },
    "W09_Medium21": {
        "name": "Medium21 21-Register Rotating Reference + Field Line",
        "channels": 21,
        "mechanisms": ["field_mediated_response", "blind_size_holdout_growth_signs"],
        "obstructed": ["local_power_source_identifiability", "two_gain_additive_recoil", "off_background_local_conserved_total"],
    },
    "W10_TwoBank23": {
        "name": "TwoBank23 23-Register Normalized Field & Negative-Turn Gap Mode",
        "channels": 23,
        "mechanisms": [
            "disjoint_cone_field_coupling",
            "16tick_gap_mode_localization",
            "evanescent_antiperiodic_tail",
            "homogeneous_bath_settling",
            "escape_and_remote_cone_bounds",
            "blind_exterior_port_forecast",
        ],
        "obstructed": ["single_flash_scalar_conservation", "passive_point_scattering_energy_balance", "parity_link_continuum"],
    },
    "W11_SignFabric": {
        "name": "1D/2D Signed Fabric (4-register period-8 shell)",
        "channels": 4,
        "mechanisms": ["4flip_translating_squares", "2d_product_plane_strobe", "frozen_24_blind_scattering"],
        "obstructed": ["period8_rectangle_conserved_total"],
    },
    "W12_Breather21_Carrier6": {
        "name": "E02 21-Channel Polarization Breather & T01 6-Channel Analog Carrier",
        "channels": 21,
        "mechanisms": ["persistent_polarization_ratio_I", "transported_analog_carrier"],
        "obstructed": ["breather_translation", "carrier_autonomous_steering"],
    },
    "W13_Capacity_Rule3210": {
        "name": "Capacity 6/24 Two-Step Angle Doubling & Rule 3210 Unit-Ray Traveler",
        "channels": 6,
        "mechanisms": ["two_step_angle_doubling", "rule3210_unit_ray_traveler"],
        "obstructed": ["25th_comparator_blind_spot", "dense_background_persistence"],
    },
    "W14_RelationalGraph": {
        "name": "Coordinate-Free Relational Graphs & Permutation-Equivariant Wiring",
        "channels": 1,
        "mechanisms": ["coordinate_free_localization", "reciprocal_matching_growth"],
        "obstructed": ["permutation_symmetric_dense_wiring_N66", "universal_metric_refraction"],
    },
    "W15_LabInstruments": {
        "name": "Engineered Laboratory Instruments (Tomography E07, Observers E08, Clocks E10, FSM E13)",
        "channels": 16,
        "mechanisms": ["active_passive_tomography", "six_level_observer_hierarchy", "multirate_clocks", "eight_frame_parity_fsm"],
        "obstructed": ["emergent_agency_unclaimed", "autonomous_scientist_unclaimed"],
    },
}

EXPLICIT_JOINT_WITNESSES: dict[frozenset[str], dict] = {
    frozenset({"standing_clock", "traveling_clock_4_headings"}): {
        "status": "joint_witnessed",
        "world_id": "W04_RollingSquare",
        "lean_fqn": "Genesis.MovingSquareLaws.coexistence",
        "note": "Standing Rest clock and all 4 cardinal traveling clocks coexist on ONE fixed ROLLER 2-ch wiring.",
    },
    frozenset({"selectable_drift_3_speeds", "exact_6step_blind_quotient"}): {
        "status": "joint_witnessed",
        "world_id": "W05_Trial19424_4ch",
        "lean_fqn": "Genesis.DriftLaws.six_predict",
        "note": "Selectable +54/-342/0 drift and exact 65-word 6-step blind quotient coexist on ONE bare 19424 rule.",
    },
    frozenset({"selectable_drift_3_speeds", "exterior_scalar_emission"}): {
        "status": "joint_witnessed",
        "world_id": "W06_Trial19424_E14_7ch",
        "lean_fqn": "Genesis.DriftLaws.swap_drift",
        "note": "Coexist on E14 7-ch ring (exterior-only steering remains NEGATIVE/UNRESOLVED across 84 trials).",
    },
    frozenset({"active_vacuum_yukawa", "rigid_mutual_attraction"}): {
        "status": "joint_witnessed",
        "world_id": "W02_TrackB_G2M1",
        "lean_fqn": None,
        "note": "Jointly witnessed in campaign Track B G2_M1 (Phi-knockout freezes delta_R=0.0000).",
    },
    frozenset({"exact_pedestal_N_E_P_conservation", "exact_energy_centroid_advance"}): {
        "status": "joint_witnessed",
        "world_id": "W08_Carry12",
        "lean_fqn": "Genesis.CurrentLaws.centroid",
        "note": "Exact N, E, P conservation and centroid law M'-M=P hold simultaneously on the uniform Carry12 pedestal.",
    },
    frozenset({"4flip_translating_squares", "2d_product_plane_strobe"}): {
        "status": "joint_witnessed",
        "world_id": "W11_SignFabric",
        "lean_fqn": "Genesis.PlaneLaws.product_step",
        "note": "Exact 2D horizontal-then-vertical product step and 4-flip translating squares coexist on W11_SignFabric.",
    },
    frozenset({"evanescent_antiperiodic_tail", "homogeneous_bath_settling"}): {
        "status": "joint_witnessed",
        "world_id": "W10_TwoBank23",
        "lean_fqn": "Genesis.TailLaws.gap",
        "note": "Evanescent antiperiodic exterior and homogeneous background settling coexist on W10_TwoBank23.",
    },
}

EXPLICIT_OBSTRUCTED_COMBINATIONS: dict[frozenset[str], dict] = {
    frozenset({"exact_pedestal_N_E_P_conservation", "off_background_local_conserved_total"}): {
        "status": "formally_obstructed",
        "world_id": "W08_Carry12",
        "lean_fqn": "Genesis.ResonanceLaws.obstruction",
        "note": "Extending local quadratic+mixed conserved totals off the uniform Carry12 pedestal is formally obstructed.",
    },
    frozenset({"selectable_drift_3_speeds", "exterior_only_drift_steering"}): {
        "status": "negative_in_tested_scope",
        "world_id": "W06_Trial19424_E14_7ch",
        "lean_fqn": None,
        "note": "84 exposure trials on E14 7-ch ring produced 0 verified exterior-only drift switches (34 unchanged, 50 lost core).",
    },
    frozenset({"two_in_two_out_survivor_census", "reflection_odd_signed_charge"}): {
        "status": "formally_obstructed",
        "world_id": "W07_Trial44176_4ch",
        "lean_fqn": "Genesis.SurvivorLaws.odd_kernel",
        "note": "20 survivor collision equations force every reflection-odd signed charge identically zero.",
    },
    frozenset({"4flip_translating_squares", "period8_rectangle_conserved_total"}): {
        "status": "formally_obstructed",
        "world_id": "W11_SignFabric",
        "lean_fqn": "Genesis.FabricLaws.background",
        "note": "All 2,112 period-8 rectangle totals on W11_SignFabric have full column rank 2,112 mod 1009 (zero conserved total).",
    },
}


def check_common_world_claim(mechanism_a: str, mechanism_b: str) -> dict:
    """Enforce Axis-10 common-world discipline: refuse unwitnessed cross-world conflations."""
    if not isinstance(mechanism_a, str) or not isinstance(mechanism_b, str) or not mechanism_a or not mechanism_b:
        raise ValueError("mechanism names must be non-empty strings")
    pair = frozenset({mechanism_a, mechanism_b})
    if pair in EXPLICIT_OBSTRUCTED_COMBINATIONS:
        return {"mechanisms": sorted(pair), **EXPLICIT_OBSTRUCTED_COMBINATIONS[pair]}
    if pair in EXPLICIT_JOINT_WITNESSES:
        return {"mechanisms": sorted(pair), **EXPLICIT_JOINT_WITNESSES[pair]}
    worlds_a = [wid for wid, w in WORLD_RECIPES.items() if mechanism_a in w["mechanisms"]]
    worlds_b = [wid for wid, w in WORLD_RECIPES.items() if mechanism_b in w["mechanisms"]]
    shared = sorted(set(worlds_a) & set(worlds_b))
    if shared:
        return {
            "mechanisms": sorted(pair),
            "status": "joint_witnessed_same_world",
            "world_id": shared[0],
            "shared_worlds": shared,
            "note": f"Both mechanisms are explicitly witnessed inside {shared[0]}.",
        }
    return {
        "mechanisms": sorted(pair),
        "status": "unwitnessed_cross_world_conflation_refused",
        "worlds_a": worlds_a,
        "worlds_b": worlds_b,
        "note": (
            "REFUSED: No explicit single-rule joint witness combines these mechanisms in one common world. "
            "Combining demonstrations from distinct recipes without a new joint witness is scientifically invalid."
        ),
    }


def common_world_compatibility_matrix() -> dict:
    """Return the complete world-isolated compatibility matrix across all registered worlds."""
    return {
        "rule": "NEVER combine independently demonstrated phenomena from different world configurations without an explicit joint witness.",
        "n_worlds": len(WORLD_RECIPES),
        "worlds": WORLD_RECIPES,
        "explicit_joint_witnesses": [
            {"mechanisms": sorted(k), **v} for k, v in EXPLICIT_JOINT_WITNESSES.items()
        ],
        "explicit_obstructed_combinations": [
            {"mechanisms": sorted(k), **v} for k, v in EXPLICIT_OBSTRUCTED_COMBINATIONS.items()
        ],
    }
