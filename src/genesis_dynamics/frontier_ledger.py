"""Scoped Encounter & Linear-Response Frontier Ledger (137 studies, 521 scope boundaries).

Preserves every empirical and algebraic encounter-study scope boundary (`setting`,
`assumptions`, `observable`, `established_claim`, and `forbidden_extrapolation`)
explicitly tagged `lean_formalized = False` so exploratory multi-body, carrier,
rail-contact, and linear-response findings remain queryable without being conflated
with Tier-1 Lean 4 theorems.
"""
from __future__ import annotations

import importlib.resources
import json
from typing import Any


def load_frontier_scope_ledger() -> dict[str, Any]:
    raw = importlib.resources.files("genesis_dynamics").joinpath("frontier_scope_ledger.json").read_text(encoding="utf-8")
    return json.loads(raw)


def frontier_ledger_summary() -> dict[str, Any]:
    led = load_frontier_scope_ledger()
    return {
        "schema_version": led["schema_version"],
        "lean_formalized": False,
        "study_family_count": led["study_family_count"],
        "scope_case_count": led["scope_case_count"],
        "sample_recent_studies": list(led["pinned_studies"].keys())[:15],
    }


def query_frontier_scope(*, study_id: str | None = None, keyword: str | None = None) -> list[dict[str, Any]]:
    if study_id is not None and not isinstance(study_id, str):
        raise TypeError("study_id must be str or None")
    if keyword is not None and not isinstance(keyword, str):
        raise TypeError("keyword must be str or None")
    led = load_frontier_scope_ledger()
    rows: list[dict[str, Any]] = led["cases"]
    if study_id is not None:
        rows = [r for r in rows if r["study_id"] == study_id]
    if keyword is not None:
        kw = keyword.lower()
        rows = [
            r for r in rows
            if kw in r["study_id"].lower()
            or kw in r["case_id"].lower()
            or kw in r["setting"].lower()
            or kw in r["established_claim"].lower()
            or kw in r["forbidden_extrapolation"].lower()
        ]
    return rows
