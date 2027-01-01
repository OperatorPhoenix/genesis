"""Command-line entrypoint for GENESIS (`genesis-dynamics` v0.1.4)."""
from __future__ import annotations

import argparse
import json

from .certificates import check_c15_consistency, emit_all_certificates, verify_certificate
from .checks import ALL_CHECK_SUITES, run_lean_companion_checks
from .experiments import (
    run_all_experiments,
    run_obstruction_suite,
    run_pass4_frontier_companion,
    run_trial19424_agreement,
)
from .frontier_ledger import frontier_ledger_summary, query_frontier_scope
from .worlds import common_world_compatibility_matrix


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="genesis-dynamics",
        description="GENESIS standalone emergent-dynamics proof verifier & interactive physics laboratory (v0.1.4)",
    )
    parser.add_argument(
        "command",
        choices=(
            "self-check",
            "families",
            "experiments",
            "obstructions",
            "certificates",
            "agreement",
            "compatibility",
            "lean-checks",
            "frontier-companion",
            "frontier-ledger",
            "lab",
        ),
        default="self-check",
        nargs="?",
    )
    parser.add_argument("--query", type=str, default=None, help="Optional keyword filter for frontier-ledger")
    parser.add_argument("--suite", action="append", default=None, help="Optional check suite name(s) for lean-checks")
    parser.add_argument("--port", type=int, default=0, help="Loopback port for `lab` HTTP server (0 = auto free port)")
    parser.add_argument("--open", action="store_true", help="Open browser tab when launching `lab`")
    args = parser.parse_args(argv)

    if args.command == "lab":
        from .lab.server import main as lab_main
        lab_args = ["--port", str(args.port)]
        if args.open:
            lab_args.append("--open")
        lab_main(lab_args)
        return 0
    if args.command in ("experiments", "families"):
        print(json.dumps(run_all_experiments(), indent=2))
        return 0
    if args.command == "obstructions":
        print(json.dumps(run_obstruction_suite(), indent=2))
        return 0
    if args.command == "agreement":
        print(json.dumps(run_trial19424_agreement(full_48=False), indent=2))
        return 0
    if args.command == "lean-checks":
        suites = args.suite if args.suite else list(ALL_CHECK_SUITES)
        print(json.dumps(run_lean_companion_checks(suites), indent=2))
        return 0
    if args.command == "frontier-companion":
        print(json.dumps(run_pass4_frontier_companion(), indent=2))
        return 0
    if args.command == "frontier-ledger":
        if args.query:
            matches = query_frontier_scope(keyword=args.query)
            print(json.dumps({"query": args.query, "match_count": len(matches), "matches": matches[:25]}, indent=2))
        else:
            print(json.dumps(frontier_ledger_summary(), indent=2))
        return 0
    if args.command == "compatibility":
        print(json.dumps(common_world_compatibility_matrix(), indent=2))
        return 0
    if args.command == "certificates":
        certs = emit_all_certificates()
        verdicts = [verify_certificate(c) for c in certs]
        print(json.dumps({"ok": all(v["ok"] for v in verdicts), "n_certificates": len(verdicts), "verdicts": verdicts}, indent=2))
        return 0 if all(v["ok"] for v in verdicts) else 1

    c15 = check_c15_consistency()
    exps = run_all_experiments()
    f_sum = frontier_ledger_summary()
    ok = bool(c15["ok"] and exps["F02_astra_cell"]["exact_backward_cancellation"] and f_sum["scope_case_count"] >= 500)
    print(
        json.dumps(
            {
                "ok": ok,
                "package": "genesis-dynamics",
                "version": "0.1.4",
                "n_families": len(exps),
                "n_c14_certificates": c15["n_certificates"],
                "n_lean_check_suites": len(ALL_CHECK_SUITES),
                "frontier_scope_cases": f_sum["scope_case_count"],
                "c15": c15,
            },
            indent=2,
        )
    )
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
