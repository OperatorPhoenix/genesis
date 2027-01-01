import json
import unittest
from itertools import product

import numpy as np

from genesis_dynamics.lab.architecture import (
    ROLLER,
    clock_spec,
    counts,
    seeds,
)
from genesis_dynamics.lab.clock_trials import census, verify
from genesis_dynamics.lab.runtime import Universe, measure
from genesis_dynamics.lab.worlds import audit


class TestDiscovery(unittest.TestCase):
    def test_forward_discovery(self):
        from genesis_dynamics.lab.architecture import amplitude, clock_seed, patch
        from genesis_dynamics.lab.clock_trials import search_report

        results = search_report()
        self.assertEqual(results["seeds"], 70)
        self.assertEqual(results["wiring_count"], 2)
        directions = [(0, 1), (1, 0), (0, -1), (-1, 0)]
        found = [h for h in results["hits"] if h["rule"] == ROLLER]
        self.assertCountEqual([h["offset"] for h in found], directions)
        for h in found:
            z = clock_seed(directions.index(h["offset"]) + 1)
            np.testing.assert_array_equal(z, patch(h["angles"], a=amplitude(8)))

    def test_symmetry_and_observed_motion(self):
        for world in ("roller", "buffered"):
            buffered = world == "buffered"
            self.assertTrue(clock_spec(buffered).is_d4_isotropic())
            hashes = set()
            for h, q in product(range(5), [-1, 1]):
                u = Universe(world=world, heading=h, direction=q)
                hashes.add(u.csr.csr_sha256)
                result = verify(u.z, u.stepper, 50, buffered)
                self.assertEqual(
                    result["shift"], [[0, 0], [0, 1], [1, 0], [0, -1], [-1, 0]][h]
                )
                self.assertEqual(result["q"], q)
                self.assertEqual(result["quarter"], 1)
                for t in range(26):
                    self.assertEqual(measure(world, u.z)["q"], q)
                    u.advance()
                r = Universe.restore(json.loads(json.dumps(u.export())))
                np.testing.assert_array_equal(r.z, u.z)
            self.assertEqual(len(hashes), 1)

    def test_integer_evaluator(self):
        # Compare all compressed images on the playback wiring against the full lattice.
        _, s = audit(clock_spec())
        from genesis_dynamics.lab.architecture import patch

        for seed in seeds():
            z = patch(seed, a=0.73)
            result = s.step(z.ravel()).reshape(z.shape)
            target = np.zeros_like(z)
            for row in counts(ROLLER, seed):
                i, j = row["site"]
                num = 8 * 0.73**3 * np.array(row["signal"])
                den = 16 / 11 + 8 * 0.73**3 * np.array(row["load"])
                target[5 + i, 5 + j] = np.sign(num) * np.maximum(
                    abs(num) / den - 2**-20, 0.0
                )
            np.testing.assert_allclose(result, target, rtol=0, atol=1e-14)

    def test_complementary_seed(self):
        # Editing only initial coordinates switches rest to travel.
        x = Universe(world="roller", heading=0)
        y = Universe(world="roller", heading=1)
        before = x.fork()
        for idx in np.flatnonzero((y.z != x.z).any(2).ravel()):
            x.edit(int(idx), y.z.reshape(-1, 2)[idx])
        x.advance(7)
        y.advance(7)
        before.advance(7)
        np.testing.assert_array_equal(x.z, y.z)
        self.assertFalse(np.array_equal(before.z, x.z))
        self.assertEqual(x.csr.csr_sha256, before.csr.csr_sha256)

    def test_census(self):
        table = census()["counts"]
        self.assertEqual(sum(table.values()), 1024)
        self.assertEqual(table["1/travel"], 4)
        self.assertEqual(table["-1/travel"], 4)
        self.assertNotIn("0/travel", table)

    def test_noise_recovery(self):
        for world in ("roller", "buffered"):
            u = Universe(world=world, noise=0.05, seed=0)
            ref = Universe(world=world)
            u.advance(64, reduce=False)
            ref.advance(64, reduce=False)
            self.assertEqual(bool(np.max(abs(u.z - ref.z)) < 1e-8), world == "buffered")
