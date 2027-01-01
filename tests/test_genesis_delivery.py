import tempfile
import unittest
from pathlib import Path

import numpy as np

from genesis_dynamics.lab import assembly, batches, challenge, search
from genesis_dynamics.lab.diversity import canonical
from genesis_dynamics.lab.inventory import OUT
from genesis_dynamics.lab.microscope import archive_cut
from genesis_dynamics.lab.runtime import Universe


class Delivery(unittest.TestCase):
    def test_limits(self):
        for term in ((1, 9, (0,)), (-1, 1, (0,)), (1, 1, (0,) * 4), (1, 1, (1,))):
            with self.assertRaises(ValueError):
                assembly.assemble([("plant", [[term]], [], [])], {})
        parts = [("root", [[(1, 1, (0,))]], [], [0])]
        with self.assertRaises(ValueError):
            assembly.assemble(parts, {(0, 0): (0, 0)})
        with self.assertRaises(ValueError):
            assembly.assemble(parts, {}, rate=0.5)
        with self.assertRaises(ValueError):
            assembly.assemble(parts, {}, tau=0)

    def test_batched(self):
        jobs = batches.examples()[-3:]
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            self.assertIsNone(batches.resume(jobs, 6, folder, limit=1))
            out = batches.resume(jobs, 6, folder)
            ref, route = batches.checked_batch(jobs, 6, "bad")
            np.testing.assert_equal(out, ref)
            self.assertEqual(route["route"], "cpu")
            with self.assertRaises(ValueError):
                batches.checked_batch(jobs, 6, schedule="async")
            next(folder.glob("*.json")).write_text('{"states":[],"key":"bad"}')
            with self.assertRaises(ValueError):
                batches.resume(jobs, 6, folder)

    def test_joint(self):
        for stimulus, v in [("none", "0"), ("pulse", "1/19"), ("negative", "-1/3")]:
            u = Universe(world="return", stimulus=stimulus)
            frames = search.run(challenge.CHOSEN, search.start(stimulus), 64)
            u.advance(64)
            np.testing.assert_equal(u.z, frames[-1])
            self.assertEqual(search.score(frames)["drift"], v)
        self.assertEqual(
            challenge.compare(challenge.cut(challenge.CHOSEN, 4), 8)["peak"], 0
        )
        self.assertGreater(challenge.compare(challenge.CHOSEN, 8)["peak"], 0.001)
        self.assertEqual(
            canonical([(1, 3, 2), (1, 2, 1)]), canonical([(1, 2, 1), (1, 3, 2)])
        )
        with self.assertRaises(ValueError):
            search.medium((1, 1, 8, 0, 1, 0), 10)

    @unittest.skipUnless((OUT / "pairs/runs.json").exists(), "archive not installed")
    def test_replay(self):
        from genesis_dynamics.lab.evidence import index

        key = "0_head_-1_-1_0"
        r = index()[key][1]
        row = r["receivers"][0]["row"]
        result = archive_cut(key, r["first"], *divmod(row, 2))
        self.assertEqual(result["onsets"][0], r["first"])
        with self.assertRaises(ValueError):
            archive_cut(key, 0, 0, 0)
