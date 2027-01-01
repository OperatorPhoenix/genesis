import unittest

import numpy as np

from genesis_dynamics.lab import carrier, polarization, response


class Research(unittest.TestCase):
    def test_shrink_boundaries(self):
        tau = 2**-20
        y = np.array([tau, tau, -tau, -tau, 0])
        dy = np.array([1, -1, 1, -1, 1])
        np.testing.assert_equal(response.shrink_ray(y, dy, tau), [1, 0, 0, -1, 0])
        np.testing.assert_equal(response.shrink_ray(y, dy, 0), dy)

    def test_unwrap(self):
        p = response.probe(1, onset=1, amplitude=1e-12)
        self.assertEqual(p["unwrapped"][-1], [[0, 48], [0, 48]])
        self.assertEqual(max(p["support_xor"]), 0)
        with self.assertRaises(ValueError):
            response.probe(onset=48)

    def test_cycle(self):
        for phase in range(4):
            z = polarization.seed(phase)
            self.assertEqual(polarization.read(z)["I"], 0)
            z[5, 2:] = z[4, 0]
            self.assertIsNone(polarization.read(z))
            self.assertIsNone(polarization.read(polarization.seed(phase, epsilon=1e-6)))
        a, b = (polarization.pulse("breather", 0, s, 1e-6, ticks=16) for s in [-1, 1])
        self.assertGreater(abs(a["last"]), 1e-12)
        self.assertAlmostEqual(a["last"], -b["last"], places=13)

    def test_mobile(self):
        _, st = carrier.build()
        for sign in (-1, 1):
            z = carrier.seed(side=sign, start=0)
            initial = carrier.read(z)
            for _ in range(15):
                z = st.step(z.ravel()).reshape(z.shape)
            r = carrier.read(z)
            self.assertEqual(r["site"], sign * 15 % 13)
            self.assertAlmostEqual(r["I"], initial["I"])
        self.assertIsNone(carrier.read(carrier.seed(aligned=True)))


class CausalTracking(unittest.TestCase):
    def test_cut(self):
        from genesis_dynamics.lab.microscope import inspect

        _, st = carrier.build()
        z = carrier.seed()
        original = z.copy()
        row = int(np.argmax(abs(st.step(z.ravel()))))
        n = int(st.csr.row_off[row + 1] - st.csr.row_off[row])
        r = inspect(st, z, row, list(range(n)))
        self.assertEqual(r["joint"], r["base"])
        self.assertEqual(r["history"][0]["first"], row)
        np.testing.assert_equal(z, original)
        with self.assertRaises(ValueError):
            inspect(st, z, row, [0, 0])

    def test_occlusion(self):
        from genesis_dynamics.lab.tracking import track

        h = np.zeros((4, 8, 8, 2))
        h[0, 1, 7, 1] = h[1, 1, 0, 1] = h[3, 1, 0, 1] = 1
        s = track(h)
        self.assertEqual(s[1]["regions"][0]["unwrapped"][1], 8)
        self.assertEqual(s[2]["lost"], [0])
        self.assertEqual(s[3]["regions"][0]["id"], [3, 0])
        with self.assertRaises(ValueError):
            track(h, -1)


class Inference(unittest.TestCase):
    def test_visible_word(self):
        from genesis_dynamics.lab.quotients import learn, refine

        self.assertEqual(learn([[0, 1], [0, -1]], 1), {(0,): {1, -1}})
        with self.assertRaises(ValueError):
            refine({1: 2}, {1: 0})

    def test_held_out(self):
        from genesis_dynamics.lab.momentum import read
        from genesis_dynamics.lab.runtime import Universe

        for stimulus, v in zip(("none", "pulse", "negative"), ("0", "1/19", "-1/3")):
            u = Universe(world="momentum", stimulus=stimulus)
            u.advance(5)
            self.assertEqual(read(u.z)["v"], v)
            np.testing.assert_equal(Universe.restore(u.export()).z, u.z)

    def test_access(self):
        from genesis_dynamics.lab.observers import experiment, observe
        from genesis_dynamics.lab.tomography import circuit

        with self.assertRaises(ValueError):
            circuit([[(-1, 4, (0,))]])
        self.assertEqual(len(experiment((0, 1), "embedded")["remaining"]), 2)
        with self.assertRaises(ValueError):
            observe((0, 1), (1, 0), "secret")
