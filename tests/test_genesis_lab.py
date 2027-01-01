"""Run from tools/atlas_tools with python -B -O -m unittest geodesic.test_lab."""

import json
import unittest

import numpy as np

from genesis_dynamics.lab.discovery import controls, sweep
from genesis_dynamics.lab.kernel import law
from genesis_dynamics.lab.runtime import Lab, Universe, measure, winding
from genesis_dynamics.lab.server import request
from genesis_dynamics.lab.worlds import WORLDS, audit


class PhysicsTests(unittest.TestCase):
    def test_reference(self):
        for name in WORLDS:
            with self.subTest(name=name):
                u = Universe(world=name)
                for _ in range(2):
                    exact = np.array(
                        law.step_exact_fraction(u.csr, u.z.ravel()), dtype=float
                    )
                    f32 = law.step_f32_csr(u.csr, u.z.ravel())
                    u.advance()
                    np.testing.assert_allclose(u.z.ravel(), exact, rtol=0, atol=2e-15)
                    np.testing.assert_allclose(f32, exact, rtol=0, atol=5e-7)
                    u.csr.verify_unmutated()

    def test_recipes(self):
        for name, sha in [
            (
                "wave",
                "7b9fc68f1a18e882b27316f57e28fb36713c9f15c0ea02712a408030591ce6e2",
            ),
            (
                "well",
                "5f11dece995c0daaa4f9f52874771617228e49093fd3bb4fb49166beb2fce63b",
            ),
            (
                "glider",
                "212b31775f5e81c21b25d255ce4656f0cb3277d5787fdb18c535f3144b64c946",
            ),
        ]:
            self.assertEqual(Universe(world=name).csr.csr_sha256, sha)

    def test_custom_graph(self):
        _csr, step = audit(
            law.GeneralHypergraphSpec.from_incoming(2, [[(1, 8, (1,))], [(1, 8, (0,))]])
        )
        self.assertGreater(step.step(np.array([1.0, 0.0]))[1], 0.0)
        with self.assertRaises(ValueError):
            Universe(world="hot", mult=9)

    def test_no_external_input(self):
        u = Universe(world="empty")
        u.advance(1000)
        self.assertFalse(u.z.any())
        self.assertGreater(u.reused, 0)
        for name in WORLDS:
            lab = Lab(world=name)
            before = lab.u.z.copy()
            json.dumps(lab.payload(), allow_nan=False)
            for channel in range(lab.u.shape[-1]):
                lab.u.inspect(0, channel)
            np.testing.assert_array_equal(before, lab.u.z)

    def test_direction_and_wrap(self):
        for direction in (-1, 1):
            u = Universe(direction=direction)
            for t in range(1, 129):
                u.advance()
                self.assertEqual(np.count_nonzero(u.z[:, 0]), 2)
                center = measure("wave", u.z)["centers"][0][0]
                self.assertAlmostEqual(center, (17.5 + t * direction) % 64)

    def test_topology(self):
        self.assertIsNone(winding(np.zeros((4, 2))))
        self.assertIsNone(winding(np.array([(1, 0), (-1, 0), (0, 1), (0, -1)])))
        for direction in (-1, 1):
            u = Universe(world="square", direction=direction)
            self.assertEqual(measure("square", u.z)["q"], 0)
            mask = np.any(u.z != 0, axis=-1)
            u.advance(2)
            for _ in range(128):
                self.assertEqual(measure("square", u.z)["q"], direction)
                np.testing.assert_array_equal(mask, np.any(u.z != 0, axis=-1))
                u.advance()
            frozen = u.z.copy()
            u.advance(4, reduce=False)
            np.testing.assert_allclose(frozen, u.z, atol=1e-13, rtol=0)

    def test_controls_and_sweep(self):
        result = controls()
        for r in result["square"]:
            self.assertEqual(r["peak"] == 0, r["knockout"])
        last = result["attraction"][-1]
        self.assertAlmostEqual(last["isolated_gap"], 7, places=8)
        self.assertAlmostEqual(last["pair_gap"], 4.859, places=3)
        results = sweep()["results"]
        self.assertEqual(len(results), 48)
        for r in results:
            if r["config"]["world"] == "wave":
                c = r["config"]
                self.assertEqual(
                    r["verdict"],
                    "extinct"
                    if c["mult"] < 3
                    else ("right" if c["direction"] == 1 else "left"),
                )

    def test_reduction_and_seek(self):
        for name in WORLDS:
            u = Universe(world=name)
            ref = u.fork()
            ref.advance(600, reduce=False)
            u.advance(600)
            self.assertEqual(u.z.tobytes(), ref.z.tobytes())
            u.seek(19)
            self.assertEqual(u.z.tobytes(), ref.frames(19, 19)[0].tobytes())
            u.advance(590)
            ref.advance(9)
            self.assertEqual(u.z.tobytes(), ref.z.tobytes())

    def test_replay(self):
        u = Universe()
        u.advance(81)
        control = u.fork()
        u.edit(34, [0.0, 0.0])
        u.advance(100)
        control.advance(100)
        self.assertFalse(np.array_equal(control.z, u.z))
        u.seek(50)
        rec = json.loads(json.dumps(u.export()))
        alt = Universe.restore(rec)
        self.assertEqual(alt.export(), rec)
        alt.advance(131)
        self.assertEqual(alt.z.tobytes(), u.frames(181, 181)[0].tobytes())
        u.edit(0, [1.0, 0.0])
        self.assertEqual(len(u.events), 1)
        self.assertEqual(u.end, 50)
        rec["csr"] = "invalid"
        with self.assertRaises(ValueError):
            Universe.restore(rec)

    def test_compare_and_restore(self):
        sid = request({"action": "new"})["sid"]

        def call(action, **kw):
            return request(dict(action=action, sid=sid, **kw))

        call("step", n=48)
        call("fork")
        call("edit", site=1, values=[0.0, 0.0])
        frame = call("step", n=8)
        self.assertGreater(frame["delta"], 0)
        record = call("export")
        before = call("undo")
        self.assertEqual(before["state"], frame["control"])
        restored = call("restore", record=record)
        self.assertEqual(restored["delta"], frame["delta"])
        valid = call("export")
        record["active"]["state"] = "damaged"
        with self.assertRaises(ValueError):
            call("restore", record=record)
        self.assertEqual(call("export"), valid)
