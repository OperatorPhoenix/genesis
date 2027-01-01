import json
import tempfile
import unittest
from pathlib import Path

import numpy as np

from genesis_dynamics.lab.architecture import clock_seed
from genesis_dynamics.lab.checks import control
from genesis_dynamics.lab.encounters import board, guard, one, save, trace
from genesis_dynamics.lab.evidence import read
from genesis_dynamics.lab.exterior import medium
from genesis_dynamics.lab.kernel import law
from genesis_dynamics.lab.stress import detect


class PairTests(unittest.TestCase):
    def test_outcome(self):
        from genesis_dynamics.lab.encounter_studies.outcomes import roller

        for buf in (False, True):
            row, h = one("parallel", buf, 1, -1, 0, n=24, steps=5)
            dual = roller(row, h)
            self.assertEqual(dual["original"]["score"]["end"], row["end"])
            self.assertEqual(
                sum(len(s["sites"]) for s in dual["observed"]["survivors"]),
                row["sites"][-1],
            )
            json.dumps(dual)

    def test_matched(self):
        for b, first in [(False, 5), (True, 9)]:
            r, h = one("head", b, 1, -1, 1, n=24, steps=6)
            self.assertEqual(r["first"], first)
            self.assertTrue(any(x["mixed"] for x in r["receivers"]))
            self.assertFalse(h[2].any())
            with tempfile.TemporaryDirectory() as tmp:
                p = Path(tmp)
                save(p, r, h)
                read(p, r)
                r["hashes"][0] = "bad"
                with self.assertRaises(ValueError):
                    read(p, r)
            r, h = one("parallel", b, 1, 1, 0, n=24, steps=6)
            self.assertIsNone(r["first"])
            self.assertTrue(guard(h[3]))
            h[3][1, 1, 5, 0] = 1e-20
            self.assertFalse(guard(h[3]))

    def test_spontaneous_detector(self):
        for b in (False, True):
            z = clock_seed(1, -1, b)
            _, st = board(b, 12)
            data = trace(st, z, 16)
            self.assertEqual(detect(data)["shift"], [0, 1])
            data[-1] = 0
            self.assertIsNone(detect(data))

    def test_perturbations(self):
        self.assertLess(max(max(r["errors"]) for r in control()), 1e-9)

    def test_exterior_symmetry(self):
        s = medium(12, spread=2)
        step = law.FastLatticeStepperF64(s)
        z = np.zeros((12, 12, 5))
        z[..., :4] = clock_seed(1, 1, True)
        u = step.step_grid(z)
        self.assertTrue(u[..., 4].any())
        np.testing.assert_allclose(np.rot90(u), step.step_grid(np.rot90(z)), atol=1e-14)
        self.assertFalse(
            law.FastLatticeStepperF64(medium(12, source=0)).step_grid(z)[..., 4].any()
        )
