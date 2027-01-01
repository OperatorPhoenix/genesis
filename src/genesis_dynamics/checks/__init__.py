"""Twelve standalone Lean-companion executable verification suites for GENESIS."""
from __future__ import annotations
import contextlib, io, runpy, sys, time

ALL_CHECK_SUITES: tuple[str, ...] = ('check_adapted', 'check_drift', 'check_encounter', 'check_fabric', 'check_many', 'check_obstructions', 'check_plane', 'check_prediction', 'check_profiles', 'check_rails', 'check_square', 'check_streams')

def run_lean_companion_checks(suites: tuple[str, ...] | list[str] | None = None) -> dict:
    """Execute the standalone Lean-companion verification suites in-process and capture summaries."""
    selected = tuple(suites) if suites is not None else ALL_CHECK_SUITES
    results = {}
    for name in selected:
        if name not in ALL_CHECK_SUITES:
            raise ValueError(f'Unknown GENESIS check suite: {name}')
        t0 = time.monotonic()
        buf = io.StringIO()
        old_argv = sys.argv[:]
        try:
            sys.argv = [name]
            with contextlib.redirect_stdout(buf):
                runpy.run_module(f'{__package__}.{name}', run_name='__main__')
        finally:
            sys.argv = old_argv
        lines = [ln.strip() for ln in buf.getvalue().splitlines() if ln.strip()]
        results[name] = {
            'ok': True,
            'elapsed_sec': round(time.monotonic() - t0, 3),
            'summary': lines[-1] if lines else 'PASS',
        }
    return {'ok': True, 'suites_executed': len(results), 'results': results}
