"""GENESIS (`genesis-dynamics`): Emergent Localized Structures, Clocks, Blind Observers,
Conservation Obstructions, and Interactive Local Physics Laboratory (Pillar VI).

Zero-torch, NumPy-only standalone package pairing an 82-module Mathlib-only Lean 4 proof
library (`Genesis`, 0 sorry, standard axioms) with 10 portable experiment families,
20 Semantic C14 v3 certificates, 12 standalone Lean-companion check suites, the offline
interactive browser/Python Physics Laboratory (`genesis_dynamics.lab`), and the 521-case
Encounter & Frontier Scope Ledger.
"""
from __future__ import annotations

from . import lab
from .certificates import (
    C14_SCHEMA_VERSION,
    check_c15_consistency,
    emit_all_certificates,
    load_theorem_index,
    verify_certificate,
)
from .checks import ALL_CHECK_SUITES, run_lean_companion_checks
from .experiments import (
    run_all_experiments,
    run_astra_traveling_cell,
    run_carry12_conservation,
    run_multibody_records_and_merger,
    run_obstruction_suite,
    run_pass4_frontier_companion,
    run_polarization_and_symmetry_wall,
    run_rolling_square_clock,
    run_sign_fabric_plane,
    run_streams_and_binding_screen,
    run_tail_cones_and_settling,
    run_trial19424_agreement,
    run_trial19424_quotient,
)
from .frontier_ledger import (
    frontier_ledger_summary,
    load_frontier_scope_ledger,
    query_frontier_scope,
)
from .substrate import (
    CANONICAL_A,
    CANONICAL_G,
    CANONICAL_G_L,
    CANONICAL_TAU,
    admit_exact_scalar,
    admit_f64_vector,
    admit_real_vector,
    audit_ol2,
    shrink_tau_exact,
    step_exact,
    step_f64,
)
from .worlds import (
    WORLD_RECIPES,
    check_common_world_claim,
    common_world_compatibility_matrix,
)

__version__ = "0.1.4"

__all__ = [
    "__version__",
    "ALL_CHECK_SUITES",
    "C14_SCHEMA_VERSION",
    "CANONICAL_A",
    "CANONICAL_G",
    "CANONICAL_G_L",
    "CANONICAL_TAU",
    "WORLD_RECIPES",
    "admit_exact_scalar",
    "admit_f64_vector",
    "admit_real_vector",
    "audit_ol2",
    "check_c15_consistency",
    "check_common_world_claim",
    "common_world_compatibility_matrix",
    "emit_all_certificates",
    "frontier_ledger_summary",
    "lab",
    "load_frontier_scope_ledger",
    "load_theorem_index",
    "query_frontier_scope",
    "run_all_experiments",
    "run_astra_traveling_cell",
    "run_carry12_conservation",
    "run_lean_companion_checks",
    "run_multibody_records_and_merger",
    "run_obstruction_suite",
    "run_pass4_frontier_companion",
    "run_polarization_and_symmetry_wall",
    "run_rolling_square_clock",
    "run_sign_fabric_plane",
    "run_streams_and_binding_screen",
    "run_tail_cones_and_settling",
    "run_trial19424_agreement",
    "run_trial19424_quotient",
    "shrink_tau_exact",
    "step_exact",
    "step_f64",
    "verify_certificate",
]
