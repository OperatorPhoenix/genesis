"""Exercise owner readouts directly against GENESIS's packed worlds."""

import json
import os
import sys

import numpy as np

from .inventory import convert
from .inventory import OUT, PILOT
from .kernel import ROOT, law
from .runtime import Universe, require
from .worlds import WORLDS


def inspect(u):
    from arche_dynamics import readout as arche

    from theia_dynamics import readout, topology

    c = u.stepper.csr
    z = u.z.ravel().astype(np.float32)
    expected = law.step_f32_csr(c, z)
    a = arche.recon_step_f32(c, z)
    b = readout.recon_step_f32(c, z)
    for o in (a, b):
        require(np.array_equal(expected, o["z_recon"]), "owner step parity")
    for k in ("pos_flux", "neg_flux", "pure_shunt_flux"):
        require(np.array_equal(a[k], b[k]), k)
    return {
        "csr": c.csr_sha256,
        "max_balance": b["max_fan_closure_residual"],
        "recruitment": topology.measure_graded_spine_recruitment(c, z)
        if len(c.edges) < 5000
        else "dense spine enumeration deferred",
        "flux": [
            float(abs(b[k]).max()) for k in ("pos_flux", "neg_flux", "pure_shunt_flux")
        ],
    }


def run():
    os.environ["ATLAS_NO_ORGANISM"] = "1"
    sys.path[:0] = [str(ROOT), str(PILOT)]
    results = {}
    for name in WORLDS:
        print(name, flush=True)
        u = Universe(world=name)
        results[name] = [inspect(u)]
        u.advance(4, reduce=False)
        results[name].append(inspect(u))
    (OUT / "instruments.json").write_text(json.dumps(results, default=convert))


if __name__ == "__main__":
    run()
