"""Additional owner protocols and continuous pre-step forcing controls."""

import inspect
import json
import os
import sys

import numpy as np

from .architecture import clock_seed
from .inventory import convert
from .encounters import board
from .inventory import OUT, PILOT, ROOT
from .runtime import require


def control():
    _, st = board(False, 12)
    runs = []
    for h in (0, 1):
        for k in range(4):
            for seed in (32451, 98204):
                rng = np.random.default_rng(seed)
                clean = clock_seed(h)
                for _ in range(k):
                    clean = clean[..., [1, 0]] * [-1, 1]
                noisy = clean.copy()
                errors = []
                for t in range(160):
                    kick = rng.uniform(-1e-12, 1e-12, noisy.shape) if t < 128 else 0
                    clean = st.step(clean.ravel()).reshape(clean.shape)
                    noisy = st.step((noisy + kick).ravel()).reshape(clean.shape)
                    require(np.array_equal(noisy != 0, clean != 0), "support")
                    errors.append(float(abs(noisy - clean).max()))
                require(max(errors) < 1e-9, "forcing")
                runs.append({"heading": h, "phase": k, "seed": seed, "errors": errors})
    return runs


if __name__ == "__main__":
    os.environ["ATLAS_NO_ORGANISM"] = "1"
    sys.path[:0] = [str(ROOT), str(PILOT)]
    from arche_dynamics import verify

    from theia_dynamics import _check_canonical_phase_and_semiconjugacy as cts
    from theia_dynamics import (
        _check_forest_tomography_and_multiscale_shears as trees,
    )
    from theia_dynamics import _check_structural_morphologies as shapes
    from theia_dynamics import _check_topology_solver as topo

    tests = {
        k: v
        for k, v in vars(verify).items()
        if k.startswith("check_") and inspect.isfunction(v)
    }
    tests.update(
        forcing=control,
        cts=cts.run_all_checks,
        morphologies=shapes.run_structural_morphologies_gate,
        tomography=trees.run_all_checks,
    )
    for name in (
        "check_exact_primitives",
        "check_beam",
        "check_optimize_planted",
        "check_subgoal_phase_ring",
    ):
        tests[name] = getattr(topo, name)
    results = {}
    for name, f in tests.items():
        print(name, flush=True)
        try:
            results[name] = {"output": f()}
        except Exception as e:  # noqa: BLE001 - record each failed protocol and fail the batch
            results[name] = {"error": repr(e)}
        (OUT / "checks.json").write_text(json.dumps(results, default=convert, indent=1))
    require(not any("error" in r for r in results.values()), "check failure")
