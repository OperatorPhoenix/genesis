"""Run after the receipts, including the independent historical cases, are available."""

import unittest

from .constraints import Scope, evaluate, finite_class, inventory, review


class ScopeTests(unittest.TestCase):
    def test_census_matches(self):
        from .census import census

        data = census()
        rows = data["rows"]
        runs = {r["key"]: r["detail"] for r in rows if r["section"] == "Archive runs"}
        self.assertEqual(len(runs), 5185)
        cross = [r for r in rows if r["section"] == "Cross-lane matches"]
        self.assertEqual(len(cross), 10)
        multi = [r for r in cross if r["status"] == "multiple positive lanes"]
        self.assertEqual(len(multi), 4)
        self.assertTrue(all(r["grain"] == "relaxed" for r in multi))
        for r in cross:
            for key in r["detail"]["runs"]:
                sample = runs[key]
                self.assertEqual(
                    r["key"],
                    "/".join(sample[k] for k in ("track", "config_hash", "csr_hash")),
                )
        self.assertEqual(
            sum(
                r["status"] == "overdamped_short_shift"
                for r in rows
                if r["section"] == "Archive runs"
            ),
            0,
        )
        self.assertEqual(
            sum(r["detail"]["regimes"]["overdamped_short_shift"] for r in multi), 12
        )

    def test_joint_ledger(self):
        from .joint_ledger import independent, ledger

        full = ledger()["rows"]
        erased = ledger(clues=False)
        self.assertNotIn("jointscale", erased["pins"])
        self.assertEqual(
            erased["rows"], {k: v for k, v in full.items() if k != "binding"}
        )
        self.assertEqual(
            [full[k]["free"] for k in ("period", "single", "dual", "mixed")],
            [2, 1, 0, 0],
        )
        self.assertEqual(full["exterior_identical"]["free"], "infinite")
        self.assertEqual(full["bank_identical"]["free"], "N−4")
        finite = ledger(bank_dimension=7)["rows"]
        self.assertEqual(
            [finite[k]["free"] for k in ("bank_registered", "bank_identical")], [5, 3]
        )
        for row in full.values():
            if row["status"] == "missing":
                self.assertIsNone(row["rank"])
                self.assertIsNone(row["free"])
        with self.assertRaises(ValueError):
            ledger(bank_dimension=3)
        with self.assertRaises(ValueError):
            independent([[1, 1], [1, 1]], [[0, 2], [1, 1]])

    def test_arrival_diagnostic(self):
        from fractions import Fraction as F

        from .sender import arrival_stats

        self.assertEqual(arrival_stats([(1, 0)]), (1, 0, 802))
        self.assertEqual(arrival_stats([(0, 1), (1, 0)]), (F(1, 2), 0, F(147, 2)))
        self.assertLess(arrival_stats([(4, 0), (-1, 0)])[2], 8)
        self.assertGreater(arrival_stats([(4, 0), (1, 0)])[2], 8)
        with self.assertRaises(ValueError):
            arrival_stats([(0, 0)])

    def test_census_keeps_miss_and_turn_control(self):
        from . import bath_census as bc
        from .fabric_freeze import ROOT, pinned

        local = ROOT / "work/geodesic_lab/natural"
        native = pinned(local / "bath_scan.json", bc.RAW)["runs"][2]
        prediction = pinned(
            ROOT / "work/geodesic_correspondence/phasepanel/audit.json", bc.PRED
        )["rows"][2]
        score = pinned(local / "bath_score.json", bc.SCORE)["comparison"][2]
        for wrong in (
            {"passes": [True, True]},
            {"cut": {"native_only": [native["triples"][0]]}},
        ):
            with self.assertRaises(ValueError):
                bc.check_row(80, 1, native, prediction, dict(score, **wrong))

    def test_first_window(self):
        from .phase_count import first_cap, word_cap

        self.assertEqual(
            first_cap(3, 1, 6), word_cap(3, sum(3 + 2 * n for n in range(7)))
        )
        for t, n in [(1024, 619), (4096, 38809847502142)]:
            self.assertLessEqual(first_cap(t, 1, n - 1) ** 25, 1 << (24 * t))
            self.assertGreater(first_cap(t, 1, n) ** 25, 1 << (24 * t))
        with self.assertRaises(ValueError):
            first_cap(1, 1, -1)

    def test_shared_phase_word_bound(self):
        from .phase_count import word_cap

        self.assertEqual(word_cap(2, 4), 256)
        self.assertEqual((word_cap(1024, 231) - 1).bit_length(), 555)
        self.assertLess(word_cap(1024, 231) ** 25, 1 << (24 * 1024))
        with self.assertRaises(ValueError):
            word_cap(0, 231)

    def test_far_read_keeps_precision_miss(self):
        from . import clear_wave as cw
        from .fabric_freeze import ROOT

        doc = cw.pinned(
            ROOT / "work/geodesic_correspondence/farfocus/audit.json", cw.FAR
        )
        local = ROOT / "work/geodesic_lab/natural"
        far = cw.pinned(local / "intercept_far.json", cw.FOLLOW)
        g = cw.pinned(local / "free_gram_bounds.json", cw.GRAM)
        data = {w["mode"]: w for w in far["rows"]}
        p = data["quiet"]["native"]["power"]
        full = data["full"]
        full["native"]["power"] = p + 1.17078895e-8
        full["native_delta"] = full["native"]["power"] - p
        with self.assertRaisesRegex(ValueError, "precision|resolution"):
            cw.verify_far(doc, far, g)

    def test_canonical_sign_ceiling(self):
        from .sign_scope import C, T, sharp

        for w in range(513):
            self.assertLessEqual(
                min(w / 2, (w + 16) / 3) / float(C + w) - float(T),
                float(sharp()) + 1e-15,
            )

    def test_launch_and_retained_minima(self):
        from .collective import minimum_sets

        launch, kept = minimum_sets([[2, 3], [2, 3], [0, 1], [0, 1]])
        self.assertEqual((len(launch), len(kept)), (2, 4))
        launch, kept = minimum_sets(
            [[2, 3], [2, 3], [0, 1], [0, 1], [4, 5], [5, 6], [6, 4]]
        )
        self.assertEqual((len(launch), len(kept)), (2, 3))
        with self.assertRaisesRegex(ValueError, "distinct parents"):
            minimum_sets([[0, 0], [0, 1]])

    def test_chord_crossing_clip(self):
        import numpy as np

        from .gap_recoil import step
        from .pair_removal import flat, views
        from .unlike_chord import push

        rng = np.random.default_rng(78324)
        z = rng.uniform(-0.3, 0.3, (2, 7, 18))
        z[:, :2] = rng.uniform(0.11, 0.14, (2, 2, 18))
        z[:, 2] = rng.uniform(0, 0.2, (2, 18))
        z[0, 2:5] = 0
        a, b = z
        expected = flat(step(views(b))) - flat(step(views(a)))
        for x, y, sign in ((a, b, 1), (b, a, -1)):
            parts = np.stack([0.4 * (y - x), 0.6 * (y - x)])
            np.testing.assert_allclose(
                push(x, y, parts).sum(0), sign * expected, rtol=0, atol=1e-14
            )

    def test_pair_censoring(self):
        import numpy as np

        from .pair_evidence import ranks

        states = np.zeros((2, 7, 10))
        states[:, 3, :8] = 0.5
        states[:, 5, :7] = 0.5
        top, seen = ranks(states)
        self.assertEqual(seen.tolist(), [[True, False], [False, True]])
        self.assertEqual(top[1, 1, 0], 0.5)

    def test_translation_episode_ticks(self):
        import numpy as np

        from .unlike_follow import groups

        loss = np.array(
            [0.11] * 3
            + [0.05]
            + [0.11] * 4
            + [0.04] * 3
            + [0.05]
            + [0.04] * 4
            + [0.12] * 4
        )
        self.assertEqual(groups(loss, 1025), [[1033, 1049], [1057, None]])

    def test_variation_price(self):
        from . import local_front as lf

        for p in (0, -1, True, 1.2, lf.F("1.101")):
            with self.assertRaises(ValueError):
                lf.variation_price(p)
        self.assertEqual(
            lf.variation_price(lf.F("1e-6"))["radius"], 227696832000000001742400000006
        )

    def test_live_equality(self):
        from . import local_front as lf

        doc = lf.pinned(
            lf.ROOT / "work/geodesic_correspondence/livechange/audit.json", lf.LIVE
        )
        lf.verify_live(doc)
        doc["return_xy_power"][3][2] = "89/1000"
        with self.assertRaisesRegex(ValueError, "return control"):
            lf.verify_live(doc)

    def test_wing_selector(self):
        from . import local_front as lf

        doc = lf.pinned(
            lf.ROOT / "work/geodesic_correspondence/wingperiod/audit.json", lf.PERIOD
        )
        lf.verify_period(doc)
        doc["selection"][1]["m"] = [1]
        with self.assertRaisesRegex(ValueError, "period selector"):
            lf.verify_period(doc)

    def test_wing_price(self):
        from . import local_front as lf

        root = lf.ROOT / "work/geodesic_correspondence"
        g, w = [
            lf.pinned(root / name / "audit.json", pin) for name, _, _, pin in lf.TAILS
        ]
        lf.verify_wing(g, w)
        with self.assertRaisesRegex(ValueError, "projected port phase"):
            lf.verify_wing(dict(g, second="b*z^2/(lambda-a*z)"), w)
        w["loss"] = "1/2"
        with self.assertRaisesRegex(ValueError, "inward cone"):
            lf.verify_wing(g, w)

    def test_separate_subsequences(self):
        from . import local_front as lf

        doc = lf.pinned(
            lf.ROOT / "work/geodesic_correspondence/typicalfront/audit.json", lf.TYPICAL
        )
        doc["path_only"][1][1] *= -1
        with self.assertRaisesRegex(ValueError, "separate subsequences"):
            lf.verify_typical(doc)

    def test_remote_clearance(self):
        from . import local_front as lf

        root = lf.ROOT / "work/geodesic_correspondence"
        doc = lf.pinned(root / "localfront/audit.json", lf.PIN)
        doc["minimum_margin"][1] += 1
        with self.assertRaisesRegex(ValueError, "leading ray"):
            lf.verify(doc, root)

    def test_decision_price_only(self):
        from . import ground_packet as gp

        for bad in (0, -1, True, 1.5):
            with self.assertRaises(ValueError):
                gp.decision_price(bad)
        doc = gp.pinned(
            gp.ROOT / "work/geodesic_correspondence/stockdecision/audit.json",
            gp.DECISION,
        )
        doc["horizons"][0]["width"] -= 1
        with self.assertRaisesRegex(ValueError, "query price"):
            gp.verify_decision(doc)

    def test_motion_rejects_shift_without_stock(self):
        from . import ground_packet as gp

        doc = gp.pinned(
            gp.ROOT / "work/geodesic_correspondence/motioncost/audit.json", gp.COST
        )
        data = gp.pinned(
            gp.ROOT / "work/geodesic_lab/natural/motion_cost.json", gp.FRAMES
        )
        w = next(
            w
            for w in data["rows"]
            if w["t"] >= 24 and not w["eligible"] and w["centers"][0] != w["centers"][1]
        )
        w["eligible"] = True
        with self.assertRaisesRegex(ValueError, "endpoint stock"):
            gp.verify_cost(doc, data)

    def test_cap_vs_exact(self):
        from .ground_packet import order_control

        witness = {(1, 2, 0, 0)}
        self.assertTrue(order_control((1, 2, 0, 0), witness)["pareto"])
        larger = order_control((1, 3, 0, 0), witness)
        self.assertEqual(
            larger, {"feasible": True, "weak": True, "pareto": False, "exact": False}
        )
        self.assertFalse(order_control((2, 3, 0, 0), witness)["weak"])
        self.assertFalse(order_control((0, 3, 0, 0), witness)["feasible"])

    def test_ground_guards(self):
        from . import ground_packet as gp

        root = gp.ROOT / "work/geodesic_correspondence"
        for key, field, value, verify in [
            ("groundmotion", "speed", "0.96", gp.verify_motion),
            ("groundescape", "later_lt", "0.0003", gp.verify_escape),
        ]:
            doc = gp.pinned(root / key / "audit.json", gp.PINS[key])
            doc[field] = value
            with self.assertRaises(ValueError):
                verify(doc)

    def test_quiet_word_price(self):
        from . import clear_wave as cw
        from .fabric_freeze import ROOT

        doc = cw.pinned(
            ROOT / "work/geodesic_correspondence/quietwords/audit.json", cw.WORDS
        )
        doc["windows"][0][1] += 1
        with self.assertRaisesRegex(ValueError, "word counts"):
            cw.verify_words(doc)

    def test_last_threshold_guard(self):
        from . import clear_wave as cw
        from .fabric_freeze import ROOT

        doc = cw.pinned(
            ROOT / "work/geodesic_correspondence/lasttick/audit.json", cw.LAST
        )
        g = cw.pinned(ROOT / "work/geodesic_lab/natural/free_gram_bounds.json", cw.GRAM)
        doc["critical"] = [0, 1]
        with self.assertRaises(ValueError):
            cw.verify_last(doc, g)

    def test_intercept_retains_cut_failures(self):
        from . import clear_wave as cw
        from .fabric_freeze import ROOT

        data = cw.pinned(ROOT / "work/geodesic_lab/natural/intercept.json", cw.REPLAY)
        case = next(w for w in data["rows"] if w["cut"] and w["mode"] == "full")
        case["events"] = [[2 * case["n"] + 1, 0, 1e-9]]
        with self.assertRaises(ValueError):
            cw.verify_panel(data)

    def test_shell_quartic(self):
        from . import reserve_price as rp
        from .fabric_freeze import ROOT

        doc = rp.pinned(
            ROOT / "work/geodesic_correspondence/stockshell/audit.json", rp.SHELL
        )
        doc["terms"]["4"] = "1"
        with self.assertRaises(ValueError):
            rp.shell_check(doc)

    def test_rank_zero_radius(self):
        from . import count_rank as cr

        a, b = {0: (0, 1)}, {0: (1, 0)}
        self.assertIsNone(cr.first(a, b, 2, True)[0])
        self.assertEqual(cr.first(a, b, 3, True)[0], 3)
        self.assertEqual(cr.first({0: (1, 3)}, {0: (3, -1)}, 1, False)[0], 1)

    def test_split_threshold(self):
        from . import phase_count as pc

        root = pc.ROOT / "work/geodesic_correspondence"
        doc = pc.pinned(root / "splitcount/audit.json", pc.split_count.PIN)
        bath = pc.pinned(root / "onebath/audit.json", pc.BATH)
        doc["peaks"][0]["central"] = [0, 1]
        with self.assertRaises(ValueError):
            pc.split_count.split_check(doc, bath, pc.BATH, pc.FIX)

    def test_phase_aperture(self):
        from . import phase_count as pc

        root = pc.ROOT / "work/geodesic_correspondence"
        phase = pc.pinned(root / "phasecount/audit.json", pc.PHASE)
        bath = pc.pinned(root / "onebath/audit.json", pc.BATH)
        peaks = pc.pinned(
            pc.ROOT / "work/geodesic_lab/natural/phase_mixed.json", pc.PEAK
        )
        with self.assertRaises(ValueError):
            pc.geometry(phase, dict(bath, offsets=[20, 6]), peaks)

    def test_travel_rejects_inflated_floor(self):
        from .lasting import ONECUT, ROOT, oneflash, pinned

        root = ROOT / "work/geodesic_correspondence"
        flash = pinned(root / "oneflash/audit.json", oneflash.PIN)
        doc = pinned(root / "flashtravel/audit.json", oneflash.TRAVEL)
        with self.assertRaises(ValueError):
            oneflash.travel_check(dict(doc, scaled_price="1/4000000"), ONECUT, flash)

    def test_oneflash_rejects_missing_clipped_cases(self):
        from .lasting import ONECUT, ROOT, oneflash, pinned

        doc = pinned(
            ROOT / "work/geodesic_correspondence/oneflash/audit.json", oneflash.PIN
        )
        with self.assertRaises(ValueError):
            oneflash.check(dict(doc, zero=0), ONECUT)

    def test_onecut_requires_slow_window_interior(self):
        from .lasting import ROOT, TWIN, onecut_limits, pinned

        doc = pinned(ROOT / "work/geodesic_correspondence/tworeturns/audit.json", TWIN)
        with self.assertRaises(ValueError):
            onecut_limits(dict(doc, slow=[35 * doc["unit"] // 100] * 2))

    def test_twins_detect_swapped_bands(self):
        from .lasting import ROOT, TWIN, TWIN_CHECK, pinned, twin_check

        doc = pinned(ROOT / "work/geodesic_correspondence/tworeturns/audit.json", TWIN)
        observed = pinned(ROOT / "work/geodesic_lab/natural/reset_two.json", TWIN_CHECK)
        with self.assertRaises(ValueError):
            twin_check(
                dict(doc, carrier=doc["detuned"], detuned=doc["carrier"]), observed
            )

    def test_reset_rank_prerequisites(self):
        from .lasting import ALIAS, RESET, ROOT, calibration_check, pinned

        doc = pinned(ROOT / "work/geodesic_correspondence/sameclock/audit.json", RESET)
        independent = pinned(ROOT / "work/geodesic_lab/natural/free_alias.json", ALIAS)
        for bad in ({"alias": "1"}, {"basis": [0, 0]}, {"weights": [[0, 1]]}):
            with self.assertRaises(ValueError):
                calibration_check(dict(doc, **bad), independent)

    def test_balance_requires_direction(self):
        from .lasting import BALANCE, DC, LIMIT, ROOT, balance_check, pinned

        base = ROOT / "work/geodesic_correspondence"
        doc = pinned(base / "balancedwrite/audit.json", BALANCE)
        limits = pinned(base / "lasting/audit.json", LIMIT)
        dc = pinned(ROOT / "work/geodesic_lab/natural/echo_stock.json", DC)
        with self.assertRaises(ValueError):
            balance_check(dict(doc, inner=doc["other"]), limits, dc)
        with self.assertRaises(ValueError):
            balance_check(dict(doc, reversed=doc["balanced"]), limits, dc)

    def test_echo_orientation(self):
        from .lasting import DC, ECHO, ROOT, echo_check, pinned

        doc = pinned(ROOT / "work/geodesic_correspondence/firstecho/audit.json", ECHO)
        check = pinned(ROOT / "work/geodesic_lab/natural/echo_stock.json", DC)
        with self.assertRaises(ValueError):
            echo_check(doc, dict(check, outputs=check["outputs"][::-1]))

    def test_tail_match_global_sign(self):
        from .entry_cost import ANGULAR
        from .paired_write import ROOT, TAIL, pinned, tail_check

        doc = pinned(ROOT / "work/geodesic_correspondence/tailmatch/audit.json", TAIL)
        tail_check(doc, ANGULAR)
        with self.assertRaises(ValueError):
            tail_check(
                dict(doc, signs=[doc["signs"][0], ["odd reversed", "u"]]), ANGULAR
            )

    def test_rootcount_rejects_bad_prices(self):
        from .paired_write import COUNT, ROOT, count_check, pinned

        doc = pinned(ROOT / "work/geodesic_correspondence/rootcount/audit.json", COUNT)
        self.assertEqual(count_check(doc)["cells"], 1830)
        for col in (0, 1, 2):
            cells = [list(row) for row in doc["cells"]]
            cells[0][col] = doc["den"][col] if col < 2 else cells[0][col] - 1
            with self.assertRaises(ValueError):
                count_check(dict(doc, cells=cells))

    def test_sender_real_fit(self):
        from fractions import Fraction as F

        from .sender import arrival_mismatch, diagnostic_bounds

        self.assertEqual(F(diagnostic_bounds()), F(17161, 11352293))
        self.assertEqual(arrival_mismatch([(1, 2)], [(-3, -6)]), 0)
        self.assertEqual(arrival_mismatch([(1, 1)], [(1, -1)]), 1)
        self.assertEqual(arrival_mismatch([(1, 0)], [(3, 4)]), F(16, 25))
        with self.assertRaises(ValueError):
            arrival_mismatch([(0, 0)], [(1, 1)])
        with self.assertRaises(ValueError):
            arrival_mismatch([(1, 1)], [(1, 1), (0, 0)])

    def test_sender_margins(self):
        from .sender import CHECK, PIN, ROOT, pinned, verify

        box = pinned(ROOT / "work/geodesic_correspondence/sender/audit.json", PIN)
        fast, slow = pinned(ROOT / "work/geodesic_lab/natural/saddle_form.json", CHECK)
        verify(box, fast)
        with self.assertRaises(ValueError):
            verify(box, slow)
        for which in ("form", "both"):
            altered = dict(box)
            altered[which] = [[[-(10**6), 10**6] for _ in range(4)] for _ in range(4)]
            with self.assertRaises(ValueError):
                verify(altered, fast)

    def test_early_slope(self):
        from .retention_window import EARLY, ROOT, early_bounds, pinned

        proof = pinned(
            ROOT / "work/geodesic_correspondence/earlyphase/audit.json", EARLY
        )
        early_bounds(proof)
        with self.assertRaises(ValueError):
            early_bounds(dict(proof, rows=[proof["rows"][0]] * 2))

    def test_angular_access(self):
        from fractions import Fraction as F

        from .entry_cost import (
            ANGULAR,
            ROOT,
            TAIL,
            angular_check,
            angular_weight,
            pinned,
        )

        root = ROOT / "work/geodesic_correspondence"
        box = pinned(root / "angularwrite/audit.json", ANGULAR)
        tails = pinned(root / "hiddeninlet/audit.json", TAIL)["tails"]
        angular_check(box, tails)
        with self.assertRaises(ValueError):
            angular_check(dict(box, weights=[1000, 25, 18, 200, 100]), tails)
        for row in tails:
            right = row["j"] > 0
            c = (-1 if right else 1) * F(row["out"][0]) / F(row["in"][0])
            for speed in (F(1, 100), F(3, 5)):
                weight = angular_weight(c, speed)
                self.assertTrue(0 < weight < 1)
                self.assertEqual(weight > F(1, 2), right)
        with self.assertRaises(ValueError):
            angular_weight(0, 0)

    def test_inward_cost(self):
        from fractions import Fraction as F

        from .entry_cost import companion_ratio

        self.assertEqual(companion_ratio(F(3, 5)), F(1, 4))
        self.assertGreater(companion_ratio(F(59, 100)), F(1, 4))
        for v in (0, -1, 1):
            with self.assertRaises(ValueError):
                companion_ratio(v)

    def test_causal_certificate(self):
        from .write_balance import CAUSAL, CAUSAL_CHECK, ROOT, causal_check, pinned

        box = pinned(
            ROOT / "work/geodesic_correspondence/causalrank/audit.json", CAUSAL
        )
        check = pinned(
            ROOT / "work/geodesic_lab/natural/causal_compare.json", CAUSAL_CHECK
        )
        causal_check(box, check)
        for change in ({"upper": "1"}, {"r_bound": 10}, {"ports": 4}):
            altered = box | change
            with self.assertRaises(ValueError):
                causal_check(altered, dict(check, certificate=altered))
        with self.assertRaises(ValueError):
            causal_check(box, dict(check, port_error=[0.0] * 7))

    def test_aperture(self):
        from .write_balance import rectangle_floor

        quartet = (2, -2, -2, 2)
        self.assertEqual(rectangle_floor(quartet, distance=10, aperture=3, ticks=3), 2)
        self.assertIsNone(rectangle_floor(quartet, distance=10, aperture=4, ticks=3))
        self.assertEqual(
            rectangle_floor((5, 1, -1, -5), distance=1, aperture=0, ticks=0), 0
        )
        with self.assertRaises(ValueError):
            rectangle_floor(quartet, distance=10, aperture=0, ticks=-1)

    def test_detuned_separation(self):
        from .write_balance import ROOT, SEAM, SEAM_CHECK, F, pinned, seam_ranks

        box = pinned(ROOT / "work/geodesic_correspondence/seamcharge/audit.json", SEAM)
        observed = pinned(
            ROOT / "work/geodesic_lab/natural/seam_check.json", SEAM_CHECK
        )
        prices = seam_ranks(box, observed)
        for key in ("same", "mixed"):
            self.assertLess(F(prices[key]), F(1, 100000))
        with self.assertRaisesRegex(ValueError, "independent detuned solve"):
            seam_ranks(box, dict(observed, alias=observed["base"]))
        # A very broad enclosure still contains the solve but cannot certify rank.
        box["alias"]["transfer"][0][0][0] = [-box["scale"], box["scale"]]
        with self.assertRaisesRegex(ValueError, "realified separation rank"):
            seam_ranks(box, observed)

    def test_fastline(self):
        from .front_return import candidate, recurrence

        base = {
            "q": 5,
            "shift": -3,
            "kind": "power",
            "history": "exact movie",
            "bounded_line": True,
            "positive_coins": True,
            "free_ahead": True,
            "retained": True,
        }
        for kind in ("power", "plus", "minus"):
            self.assertEqual(recurrence(**(base | {"kind": kind})), "excluded")
            self.assertEqual(
                recurrence(**(base | {"q": 7, "shift": 5, "kind": kind})),
                "excluded" if kind == "plus" else "unresolved",
            )
        for missing in (
            {"shift": -2},
            {"q": 10, "shift": 6},
            {"free_ahead": False},
            {"positive_coins": False},
            {"history": "one comparison"},
            {"bounded_line": False},
            {"retained": False},
        ):
            self.assertEqual(recurrence(**(base | missing)), "unresolved")
        base.update(history="vanishing error on expanding windows")
        self.assertEqual(recurrence(**base), "unresolved")
        self.assertEqual(recurrence(**base, uniform_limit_guards=True), "excluded")
        trial = {"mass": 0.2, "shift": {"plus": 2, "minus": 0.001, "diff": -0.05}}
        for floor, result in (
            (None, "unresolved"),
            (0.18, "insufficient stock"),
            (0.1, "finite candidate"),
        ):
            self.assertEqual(candidate(trial, wave_tol=0.002, min_stock=floor), result)

    def test_joint_diameter(self):
        from fractions import Fraction as F

        from .diameter import screen

        v = F(7, 9)
        flags = {"nominal_line": True, "common_positive_subsequence": True}
        self.assertEqual(screen(v, -v, **flags), "exclude joint stocks")
        self.assertEqual(screen(F(15546442, 10**7), 0, **flags), "unresolved")
        for k in flags:
            self.assertEqual(screen(v, -v, **(flags | {k: False})), "unresolved")
        self.assertEqual(screen(0.78, -0.78, **flags), "unresolved")

    def test_holder(self):
        from fractions import Fraction as F

        from .mode_chart import holder_screen

        for p, d, a in ((1, "slow", F(2, 3)), (3, "fast", F(1, 2))):

            def test(alpha, chart=True, order=p, direction=d):
                return holder_screen(
                    regularity=order,
                    alpha=alpha,
                    direction=direction,
                    nominal_localized_chart=chart,
                )

            self.assertEqual(test(a), "unresolved")
            self.assertEqual(test(a + F(1, 1000)), "exclude probe tangent")
            self.assertEqual(test(1, False), "unresolved")
        self.assertEqual(test(1, order=1, direction="fast"), "unresolved")

    def test_edge_matrix(self):
        from fractions import Fraction

        from .edge_matrix import certificate

        defect, bound = certificate()
        self.assertLess(defect, Fraction(3, 1000))
        self.assertLess(bound, 8000)

    def test_edge_filter(self):
        from .edge_filter import ANTI, conclusion

        flags = {
            "bounded_free_exterior": True,
            "vanishing_port": True,
            "filtered_square_root": True,
            "combined_norm_limit": True,
        }
        self.assertEqual(conclusion(ANTI, **flags), "strong")
        self.assertEqual(conclusion((5, -6, 5), **flags), "unresolved")
        self.assertEqual(conclusion((5, 6, 5), **flags), "unresolved")
        for key in flags:
            self.assertEqual(
                conclusion(ANTI, **(flags | {key: False})),
                "dyadic mean square" if key == "combined_norm_limit" else "unresolved",
            )

    def test_wing_prefix(self):
        from .wing_prefix import check

        for r in (1, 2, 3, 4, 8, 16, 32):
            edges = check(r)
            # Inward rows span the outward kernel, even with nonzero input.
            self.assertEqual(len(edges), r)
            self.assertEqual(edges[0][1][-1], 1)

    def test_proximity(self):
        from .nearby import proximity

        self.assertEqual(len(proximity()), 8)

    def test_nearby(self):
        from fractions import Fraction as F

        from .nearby import ROOT, np, transport, verify

        self.assertGreater(verify(), F(7611, 100000))
        # Stored short windows test indexing only, before the late-time guard.
        with np.load(ROOT / "work/geodesic_lab/natural/body_frames.npz") as frames:
            checks = [
                transport(frames[k], i)
                for k in frames.files
                if k.endswith("_wave")
                for i in (0, 1)
            ]
        self.assertEqual(len(checks), 16)
        self.assertGreater(max(abs(r["site"] - r["half"]) for r in checks), 0.5)

    def test_coflow_caps(self):
        from fractions import Fraction as F
        from math import ceil

        from .strip_bound import LIMIT, ROOT, pinned, split

        doc = pinned(
            ROOT / "work/geodesic_correspondence/coflow/audit.json",
            "cf5ce2a476b8b037598d03b1185c1a261a000d626f8c54e1c85d28ddbf435924",
        )
        self.assertEqual(F(doc["maximum"]), LIMIT)
        for m, h, k, cap, *target in doc["rows"]:
            q = F(m, 1000)
            # The other class writes the odd field used by the first class.
            a, b = split(LIMIT, q)
            self.assertEqual(split(q, LIMIT), [b, a])
            self.assertLessEqual(a, F(h, 10**12))
            self.assertLessEqual(b, F(k, 10**12))
            # Positive slack permits a neighborhood even at the named mass.
            for x in (a, split(LIMIT, q + F(1, 10**10))[0]):
                diagonal = (3 + 8 * x - 3 * x * x) / (5 * (1 + x * x))
                self.assertEqual(ceil(diagonal * 10**9), cap)
            if target:
                v, fraction = map(F, target)
                d = F(cap, 10**9)
                self.assertLess(d, v)
                self.assertEqual((v - d) / (F(883610457, 10**9) - d), fraction)

    def test_quantile_scope(self):
        from fractions import Fraction as F

        from .fast_stock import quantile_screen

        flags = {
            "nominal_weak_line": True,
            "scaling_limit": "joint space-time limit",
            "observable": "interior quantile derivative",
        }

        def check(*rows, **changes):
            return quantile_screen(rows, **(flags | changes))

        fast = (1, 0, F(2, 3), F(342, 1000))
        self.assertEqual(check(fast), "exclude local stock cap")
        self.assertEqual(check((1, 0, F(2, 3), F(343, 1000))), "unresolved")
        self.assertEqual(check((1, 0, F(3, 5), 0)), "unresolved")
        self.assertEqual(check((1, 0, F(601, 1000), 0)), "exclude local stock cap")
        a = (1, 0, F(7, 9), None)
        self.assertEqual(
            check(a, (1, 1, -F(7, 9), None)), "exclude simultaneous quantile claims"
        )
        self.assertEqual(check(a, a), "unresolved")
        self.assertEqual(
            check(a, (1, 0, -F(7, 9), None)),
            "exclude unequal velocities at coincident ranks",
        )
        self.assertEqual(check(a, (2, 1, -F(7, 9), None)), "unresolved")
        for obs in ("fitted peak", "snapshot j/n", "tracked particle"):
            self.assertEqual(check(fast, observable=obs), "unresolved")
        self.assertEqual(check(fast, scaling_limit="single time"), "unresolved")

    def test_speed_atoms(self):
        from fractions import Fraction as F

        from .fast_stock import atom_floor, atom_screen

        flags = {"nominal_weak_line": True, "convergence": "whole occupied sequence"}
        speed = F(2, 3)
        self.assertEqual(atom_floor(-F(601, 1000), support=True, **flags), F(1, 10**6))
        self.assertIsNone(atom_floor(F(3, 5), support=True, **flags))
        self.assertIsNone(atom_floor(speed, support=False, **flags))
        floor = atom_floor(speed, support=True, **flags)
        self.assertGreaterEqual(floor, F(340, 1000))
        self.assertEqual(atom_screen({speed: floor}, **flags), "unresolved")
        self.assertEqual(
            atom_screen({-speed: floor - F(1, 10**9)}, **flags), "exclude atom cap"
        )
        self.assertEqual(
            atom_screen({F(7, 9): None, -F(7, 9): None}, **flags), "exclude support set"
        )
        for change in (
            {"convergence": "subsequence"},
            {"convergence": "finite samples"},
            {"nominal_weak_line": False},
        ):
            self.assertEqual(atom_screen({speed: 0}, **(flags | change)), "unresolved")

    def test_fast_stock(self):
        from .fast_stock import audit, pair_screen

        flags = {
            "nominal_weak_line": True,
            "exhaustive_finite": True,
            "limiting_stocks": True,
            "fastest_power_returns": True,
            "free_ahead": True,
        }
        self.assertEqual(len(audit()[0]), 27)
        for pair in ((5, 6), (6, 19), (9, 9), (14, 6), (6, 14)):
            self.assertEqual(pair_screen(*pair, **flags), "excluded")
        for pair in ((8, 8), (6, 13), (13, 6), (4, 6)):
            self.assertEqual(pair_screen(*pair, **flags), "unresolved")
        for key in flags:
            self.assertEqual(pair_screen(9, 9, **(flags | {key: False})), "unresolved")

    def test_strip_bound(self):
        from fractions import Fraction as F

        from .strip_bound import screen

        args = {"nominal_line": True, "positive_outward_limsup": True, "speed": F(2, 3)}
        self.assertEqual(screen(**args), "unresolved")
        for m in (327, 340):
            self.assertEqual(
                screen(**args, eventual_stock=F(m, 1000)),
                "exclude joint stock and speed",
            )
        self.assertEqual(
            screen(**args, eventual_stock=F(327, 1000), sigma=F(2, 3)), "unresolved"
        )
        self.assertEqual(screen(**args, eventual_stock=0.327), "unresolved")
        args["speed"] = F(883610458, 10**9)
        self.assertEqual(screen(**args), "exclude global speed")
        args["nominal_line"] = False
        self.assertEqual(screen(**args), "unresolved")

    def test_speed_filter(self):
        from fractions import Fraction as F

        from .stock_filter import caps, speed_filter

        scope = {
            "nominal_setup": True,
            "positive_occupied_limsup": True,
            "outward_limit": F(918696, 10**6),
        }
        self.assertEqual(speed_filter(**scope), "exclude occupied product")
        for key in ("nominal_setup", "positive_occupied_limsup"):
            self.assertEqual(speed_filter(**(scope | {key: False})), "unresolved")
        p = F(17, 20)
        scope.update(outward_limit=F(892588, 10**6), late_cap=p)
        self.assertEqual(speed_filter(**scope), "exclude late cone cap")
        self.assertEqual(
            speed_filter(**scope, sigma=scope["outward_limit"]), "unresolved"
        )
        scope.update(outward_limit=dict(caps())[p])
        self.assertEqual(speed_filter(**scope), "unresolved")

    def test_stock_filter(self):
        from dataclasses import replace
        from fractions import Fraction as F

        from .stock_filter import Recovery

        s = Recovery(True, True, True, True, True, True)
        self.assertEqual(
            replace(s, single_with_velocity_limit=True).screen(),
            "exclude full recovery",
        )
        for speeds in ((-1, F(599, 1000)), (-F(59, 100), 1), (0,), (1,), (-1,)):
            self.assertEqual(
                replace(s, finite_limiting_velocities=speeds).screen(),
                "exclude full recovery",
            )
        for speeds in (None, (), (-F(3, 5), F(3, 5)), (-1, 1), (0.2,), (None,)):
            self.assertEqual(
                replace(s, finite_limiting_velocities=speeds).screen(), "unresolved"
            )
        for name in list(s.__dataclass_fields__)[:6]:
            self.assertEqual(
                replace(s, single_with_velocity_limit=True, **{name: False}).screen(),
                "unresolved",
            )

    def test_local_exit_scope(self):
        from .dark_escape import MOVIES, local_screen

        for movie in MOVIES:
            scope = {
                "nominal_line": True,
                "pure_nonzero_Q": True,
                "weak_limit": True,
                "occupied_forced_cone": True,
                "movie": movie,
                "radius": 19,
                "period": 16,
                "shift": 0,
            }
            self.assertEqual(local_screen(**scope), "exclude rigid repetition")
            self.assertEqual(
                local_screen(**(scope | {"shift": -100, "global_closeness": True})),
                "exclude rigid repetition",
            )
            for missing in (
                {"period": 32},
                {"radius": 18},
                {"shift": 100},
                {"shift": 0.5},
                {"claim": "same witness"},
                {"claim": "permanent record"},
                {"claim": "departure by t96"},
                {"movie": "signed x"},
                {"pure_nonzero_Q": False},
            ):
                self.assertEqual(local_screen(**(scope | missing)), "unresolved")

    def test_dark_escape_scope(self):
        from .dark_escape import screen

        flags = {
            "nominal_line": True,
            "only_b22_real": True,
            "nonzero": True,
            "weak_limit": True,
            "registered_small_tube": True,
            "occupied_forced_cone": True,
        }
        target = "indefinite confinement"
        self.assertEqual(
            screen(**flags, claim=target), "exclude indefinite confinement"
        )
        for k in flags:
            self.assertEqual(screen(**(flags | {k: False}), claim=target), "unresolved")
        for claim in (
            "departure by tick 96",
            "translation",
            "permanent record",
            "survival",
            "destruction",
        ):
            self.assertEqual(screen(**flags, claim=claim), "unresolved")

    def test_launch_scope(self):
        import numpy as np

        from .turn_floor import launch

        z = np.ones((2, 8)) * 0.1
        h = np.zeros(8)
        for wedge, dark in ((False, True), (True, False)):
            self.assertIsNone(launch(z, h, active_wedge=wedge, empty_odd=dark))
        for invalid in (z * 0, z * 10):
            self.assertIsNone(launch(invalid, h, active_wedge=True, empty_odd=True))
        result, _, _ = launch(z, h, active_wedge=True, empty_odd=True)
        self.assertAlmostEqual(result["d"], 0.28)

    def test_strain_controls(self):
        from .opposition import exact
        from .strain_score import verdict

        self.assertEqual(verdict("a", "b", -1, -1, "b")["result"], "tie")
        self.assertEqual(verdict("a", "b", -1, -2, "a")["result"], "hit")
        self.assertEqual(exact(), (4, 4))

    def test_filter_scope(self):
        from dataclasses import replace

        from .mirror_selection import Selection, gap4

        s = Selection(True, True, True, True, True, True)
        self.assertEqual(s.restriction(), "multiple of H")
        self.assertEqual(
            replace(s, affine_local_moment_forces_H_divisor=False).restriction(),
            "lags 0 and 2 only",
        )
        for key in (
            "scalar_laurent",
            "reflection_even",
            "parity_invariant",
            "conserved_all_mirrored_gaps",
            "no_mixed_compensation",
        ):
            self.assertIsNone(replace(s, **{key: False}).restriction())
        self.assertEqual(gap4(1), gap4(-1))

    def test_positive_scope(self):
        from dataclasses import replace

        from .positive_offset import CenterScope

        s = CenterScope(True, True, True, True, True, True)
        self.assertTrue(s.obstruction())
        for k in vars(s):
            self.assertIsNone(replace(s, **{k: False}).obstruction())

    def test_relative_link(self):
        from dataclasses import replace
        from itertools import product

        from .link_scope import LinkScope, factors

        for x, y, u, v in product(range(-2, 3), repeat=4):
            self.assertEqual(
                factors(x, y, u, v),
                (-2 * x * (3 * u + 4 * v), 2 * (-4 * x + 3 * y) * v),
            )
        scope = LinkScope(True, True, True, True, True, True)
        self.assertEqual(scope.requirement(), "identity")
        self.assertEqual(
            replace(scope, exterior_identity=False).requirement(), "reciprocal scalings"
        )
        for key in (
            "free_calibration",
            "full_weak_product",
            "continuous_finite_range",
            "independent_site_signs",
            "zero_mixed_compensation",
        ):
            self.assertIsNone(replace(scope, **{key: False}).requirement())
        # Two equal marginal laws carry opposite pair products.
        self.assertEqual(sorted((-1, 1)), sorted((1, -1)))
        self.assertNotEqual(sum(x * x for x in (-1, 1)), sum(x * (-x) for x in (-1, 1)))

    def test_grain_boundary(self):
        from .grain_filter import Fraction, excludes

        for w in ((0, 1), (1, 0), (3, 4), (-1, 1), (0, 0)):
            result = excludes(Fraction(3533, 100), 17, 0.66, calibrated=True, weights=w)
            self.assertIs(result, True if min(w) >= 0 and max(w) > 0 else None)
        self.assertIsNone(excludes(36, 1, 0, calibrated=False, weights=(1, 1)))
        self.assertFalse(excludes(36, 17, 1, calibrated=True, weights=(1, 1)))

    def test_missing_and_wildcard(self):
        s = Scope("a", "b", "c", "d", "e")
        self.assertEqual(evaluate(s, {"p": True}, [])["status"], "missing")
        with self.assertRaises(ValueError):
            evaluate(s, {}, [])
        f = {"scope": vars(s), "key": "p", "id": "one", "value": False}
        self.assertEqual(
            evaluate(Scope("*", "b", "c", "d", "e"), {"p": True}, [f])["conflicts"],
            ["one"],
        )
        self.assertEqual(
            evaluate(Scope("other", "b", "c", "d", "e"), {"p": True}, [f])["outside"],
            ["one"],
        )
        self.assertEqual(evaluate(s, {"p": False, "q": True}, [f])["status"], "missing")

    def test_no_vacuous_necessity(self):
        statuses = {"a": {"status": "conflict"}, "b": {"status": "conflict"}}
        self.assertFalse(finite_class(statuses, {"a"})["necessary"])
        statuses["a"]["status"] = "survives"
        self.assertTrue(finite_class(statuses, {"a"})["necessary"])
        statuses["b"]["status"] = "missing"
        self.assertFalse(finite_class(statuses, {"a"})["necessary"])

    def test_foreign_support(self):
        from .geometry_scope import orbit_floor

        for d in (1, 2):
            self.assertEqual(orbit_floor(64 + d, d, 1), 64)
            self.assertGreater(min(orbit_floor(65 + d, d, s) for s in range(1, 7)), 64)
            for s in (0, 65):
                with self.assertRaises(ValueError):
                    orbit_floor(65 + d, d, s)

    def test_fibers(self):
        from dataclasses import replace

        from .fibers import History, test_fibers

        a = History("a", ("law", "tick", "exact"), 0, ((1, 0), (2, 1)), ((2, 3),), 1)
        b = replace(a, name="b", later=((1, 1), (2, 1)), total=2)
        self.assertEqual(test_fibers([a])["status"], "untested")
        self.assertEqual(test_fibers([a, b])["splits"], [["a", "b", 1]])
        self.assertEqual(test_fibers([a, b])["reverse"], [["a", "b", 2]])
        with self.assertRaises(ValueError):
            test_fibers([a, replace(b, scope=("law", "strobe", "exact"))])
        with self.assertRaises(ValueError):
            test_fibers([a, replace(b, later=((1, 0),))])

    def test_null(self):
        from fractions import Fraction

        from .null_review import exact_null

        result = exact_null()
        self.assertEqual(result["delta"][:2], ["0", "0"])
        self.assertGreater(Fraction(result["delta"][2]), 0)

    def test_pair_launch(self):
        import numpy as np

        from .pair_clocks import diff, kick, mix, reflect, template

        for d, t in ((6, 0), (9, 5), (24, 2), (48, 8)):
            q = mix(512, d, t)
            a = template(512, 0, 0)
            b = template(512, t, d)
            v = kick(q, 256, 1e-6)
            self.assertLess(diff((*q[:3], -q[3], -q[4]), reflect(reflect(q))), 1e-12)
            for k in (3, 4):
                for parity in (0, 1):

                    def power(state, lane=k, p=parity):
                        return np.sum(state[lane][:, p::2] ** 2)

                    self.assertAlmostEqual(power(q), power(a) + power(b), places=12)
                    self.assertAlmostEqual(power(q), power(v), places=12)

    def test_port_scope(self):
        from .port_score import scope

        for quiet, identical, ticks in (
            (False, True, 1600),
            (True, False, 1600),
            (True, True, 1601),
        ):
            self.assertFalse(scope(quiet=quiet, identical=identical, ticks=ticks))

    def test_pin_filter(self):
        from fractions import Fraction as F

        from .pin_filter import screen

        base = {
            "rule": "new128 negative",
            "paired": True,
            "infinite_line": True,
            "square_summable": True,
            "exact_return_ticks": 16,
            "interior": F(2, 10**9),
            "far_h": 0,
            "far_r": 0,
            "far_wave": F(1, 50000),
        }
        tiny = F(1, 10**15)
        self.assertEqual(
            screen(**base, claim="linear stability", power_upper=tiny),
            "exclude linear stability",
        )
        self.assertEqual(
            screen(**base, claim="broken quarter symmetry"), "exclude symmetry breaking"
        )
        self.assertEqual(screen(**base, odd_lower=tiny), "exclude odd capture")
        self.assertEqual(
            screen(**base, difference_lower=tiny, power_upper=0), "exclude write"
        )
        self.assertEqual(
            screen(**base, difference_lower=74000 * tiny, power_upper=tiny),
            "unresolved",
        )
        for delta in (
            {"infinite_line": False},
            {"exact_return_ticks": None},
            {"exact_return_ticks": 32},
            {"rule": "other"},
            {"far_r": F(3, 10**9)},
            {"interior": 0.0},
        ):
            self.assertEqual(
                screen(**(base | delta), claim="linear stability"), "unresolved"
            )
            self.assertEqual(screen(**(base | delta), odd_lower=tiny), "unresolved")

    def test_velocity(self):
        from .velocity_bound import exclusion

        def status(sites=17, tail=0.0, lossless=True, common=True):
            return exclusion(
                0.6, sites, 1, 1.0, tail, lossless=lossless, common_time=common
            )["status"]

        self.assertEqual(status(), "exclude")
        self.assertEqual(status(tail=0.25), "unresolved")
        for s in (status(4), status(2), status(lossless=False), status(common=False)):
            self.assertEqual(s, "missing")

    def test_trapping(self):
        import numpy as np

        from .trapping import free_reference, screen

        # Unit translation with U=2 and P=-1. Both profiles return translated.
        d = np.zeros((2, 2, 6))
        d[0, :, 1] = [2, -1]
        d[1, :, 2] = [2, -1]
        f = d[:1].copy()
        result = screen(d, f, clock="step", rule="translation")
        self.assertEqual(result["status"], "unresolved")
        self.assertNotEqual(result["U"], result["P"])
        self.assertIsNone(free_reference(1, 0.82, 0, compatible=False))
        # Keep the energy fixed and move only the signed profile.
        d[1, 0] = d[0, 0]
        f[:, 0] = 0
        self.assertEqual(screen(d, f, clock="step", rule="split")["status"], "reject")
        self.assertEqual(
            screen(d, f * 0, clock="step", rule="split")["status"], "missing"
        )

    def test_live(self):
        inv = inventory()
        self.assertFalse(inv["missing_files"])
        self.assertEqual(inv["joint_ledger"]["rows"]["dual"]["rank"], 2)
        self.assertEqual(inv["selection"], [[3, 133], [3, 13]])
        from . import retention_window as rw

        r = review(inv)
        finite = Scope(rw.RULE, rw.ACCESS, rw.BASIN, "8192 ticks", rw.ENTRY)
        self.assertEqual(
            evaluate(finite, {rw.OPEN: True}, inv["facts"])["status"], "missing"
        )
        finite = Scope(rw.RULE, rw.PROBE_ACCESS, rw.BASIN, "8192 ticks", rw.ENTRY)
        self.assertEqual(
            evaluate(finite, {rw.MEAGER: True}, inv["facts"])["status"], "missing"
        )
        for key in (
            "early_bound",
            "early_binary",
            "early_decimal",
            "angle_open",
            "angle_loss",
            "angle_volume",
            "angle_split",
            "entry_signed",
            "entry_signed_life",
            "entry_field",
            "entry_field_life",
            "entry_volume",
            "entry_slice",
            "entry_inward",
            "causal_open",
            "causal_transfer",
            "joint_weights",
            "write_area",
            "probe_meager",
            "entry_meager",
            "settle_clipped",
            "settle_capped",
        ):
            self.assertEqual(r["checks"][key]["status"], "survives")
        for obs, prep in ((rw.TRACE, rw.CLIPPED), (rw.APERTURE, rw.CAPPED)):
            finite = Scope(rw.RULE, prep, obs, "8192 ticks", rw.SETTLE)
            self.assertEqual(
                evaluate(finite, {rw.PINS_SETTLE: True}, inv["facts"])["status"],
                "missing",
            )
        for obs in (rw.TRACE, rw.STATE):
            finite = Scope(rw.RULE, rw.TUBE, obs, "8192 ticks", rw.LOCAL)
            self.assertEqual(
                evaluate(finite, {rw.STAYS: True}, inv["facts"])["status"], "missing"
            )
        for obs in (rw.FULL, rw.FIELD):
            finite = Scope(rw.RULE, rw.GUARDS, obs, "8192 ticks", rw.GRADE)
            self.assertEqual(
                evaluate(finite, {rw.CLAIM: True}, inv["facts"])["status"], "missing"
            )
        self.assertEqual(r["checks"]["neutral_chart"]["status"], "survives")
        from .comb_check import claims as comb_cases
        from .field_scope import claims as field_cases
        from .lasting import cases as lasting_cases
        from .linear_scope import cases as linear_cases
        from .paired_write import cases as write_cases
        from .phase_count import cases as phase_cases
        from .sender import (
            diagnostic_cases,
            leading_cases,
            power_cases,
            release_cases,
            two_cases,
        )
        from .translation_check import claims as translation_cases

        for name, *_ in comb_cases():
            self.assertEqual(r["checks"]["comb_" + name]["status"], "survives")
            self.assertEqual(r["checks"]["wrong_comb_" + name]["status"], "missing")
        for name, *_ in translation_cases():
            self.assertEqual(r["checks"]["translation_" + name]["status"], "survives")
            self.assertEqual(
                r["checks"]["wrong_translation_" + name]["status"], "missing"
            )
        for _, name, *_ in linear_cases():
            self.assertEqual(r["checks"]["linear_" + name]["status"], "survives")
            self.assertEqual(r["checks"]["wrong_linear_" + name]["status"], "missing")
        for name, *_ in field_cases():
            self.assertEqual(r["checks"]["field_" + name]["status"], "survives")

        for name, *_, value in [*write_cases(), *lasting_cases(), *phase_cases()]:
            self.assertEqual(
                r["checks"][name]["status"], "survives" if value else "conflict"
            )
        for name, *_ in leading_cases():
            self.assertEqual(r["checks"][name]["status"], "survives")
            self.assertEqual(r["checks"][name + "_survival"]["status"], "missing")

        for name, *_ in [
            *power_cases(),
            *release_cases(),
            *diagnostic_cases(),
            *two_cases(),
        ]:
            self.assertEqual(r["checks"][name]["status"], "conflict")
        for name in (
            "pair_lock",
            "pair_kick",
            "partner_1792",
            "tangent_expansion",
            "graft_1792",
            "local_exit_0",
            "local_exit_1",
            "joint_79",
            "beat_interval",
            "echo_exact",
            "sender_six_signed",
            "sender_six_field",
            "sender_parity_signed",
            "sender_parity_field",
            "early_tiny",
            "angle_profile",
            "entry_companion",
            "span_short",
            "stock_bins",
            "stock_series",
            "stock_jet",
            "seam_excess",
            "joint_band",
            "joint_extra",
            "forced_odd",
            "write_movie",
            "write_odd",
            "probe_open",
            "entry_open",
            "settle_cloud",
            "tube_state",
            "tube_field",
            "neutral_extra",
            "neutral_off",
            "retention_full",
            "retention_field",
            "retention_extension",
            "chart_cost",
            "chart_holder",
            "chart_tangent",
            "fast_fourth",
            "beat_forced",
            "beat_closed",
            "couplededge",
            "edgefield",
            "edgepower",
            "anti_strong",
            "slow_mean",
            "slow_strong",
            "quantile",
            "atomless_fast",
            "strip_bound",
            "speed_cap",
            "q5_power",
            "fading_ray",
            "stock_single",
            "registered_escape",
            "fast_drive",
            "slow_drive",
            "remote_unresolved",
            "stable_box",
            "all_masks",
            "launch_phase",
            "turn_phase_exact",
            "first_cancel",
            "radius_8",
            "radius_center",
            "filtered_pair",
            "selected_scalar",
            "paired_refire",
            "paired_factor",
            "positive_intercept",
            "matched_offset",
            "compact_drift",
            "balanced_summary",
            "sign_reader",
            "relative_link",
            "latent_power",
            "joint_baseE",
            "joint_baseP",
            "charge_E",
            "charge_P",
            "grain_budget",
            "relocated",
            "affine_clock",
            "body_emit",
            "body_turn",
            "active_blind_fixed_r",
            "active_blind_zero_h",
            "active_development_zero_h",
            "port_invalid",
            "phase_rank",
            "site_movie",
            "angle_alone",
            "reset_required",
            "scalar_score",
            "mode_veto",
            "recoil_budget",
            "path_seed",
            "remote_tail",
            "gap_modes",
            "reader_clean",
            "reader_right",
            "joint_sign",
            "probe_left",
            "velocity_width",
            "null_flash",
            "flash_drift",
            "cold_spin",
            "cold_class",
            "linear_gap",
            "unsigned_gap",
            "phase_escape",
            "gap_phase",
            "gap_lock",
            "trapping",
            "focus",
            "free_phase",
            "density",
            "tails",
            "joint_debris",
            "free_superposition",
            "phase",
            "precontact",
            "product",
            "reciprocal",
            "reciprocal_guard",
            "jet",
            "stripe",
            "long",
            "reference",
            "alternate",
            "centroid",
            "background",
            "normalized",
            "word_capacity",
            "sector",
            "comparator",
            "sensitivity",
            "budget",
            "exchangeable",
            "contacts",
            "pruning",
            "pulse_limit",
            "radius",
            "unselected",
            "walk",
            "repeat",
            "query",
            "broader",
            "truth",
            "relay",
            "agreement",
            "independent",
            "early",
            "readout",
            "calibration",
            "shift",
            "bias",
            "headon",
            "odd",
            "power",
            "decoder",
            "free",
        ):
            self.assertTrue(r["checks"][name]["conflicts"], name)
        for name in (
            "tangent_scope",
            "charge_wrong_scope",
            "graft_scope",
            "port_scope",
            "pair_stability",
            "recoil_scope",
            "velocity_scope",
            "gap_transfer",
            "trapping_scope",
            "phase_collision",
            "phase_fabric",
            "fabric_carry",
            "beyond_shell",
            "cross_rule",
            "wider",
            "different_reader",
            "stars",
            "weak_transfer",
            "forever",
            "late_record",
            "q6_minus",
            "separate_79",
            "echo_float",
            "echo_one",
            "echo_write",
            "probe_opposite",
            "phase_fresh",
            "phase_adaptive",
            "phase_general_cap",
            "phase_marginal",
            "phase_extra",
            "phase_all_events",
            "phase_no_history",
            "phase_sufficient",
            "phase_biased",
            "far_precision",
            "far_every",
            "far_finite",
            "wrong_sign_life",
            "wrong_sign_poisson",
            "wrong_sign_visible",
            "wrong_sign_cut",
            "wrong_sign_sharp",
            "wrong_sign_toggle",
            "wrong_sign_rectangle",
            "wrong_sign_wired",
            "wrong_sign_held",
            "wrong_sign_settle",
            "wrong_sign_forced",
            "wrong_field_tail",
            "wrong_field_contrast",
            "wrong_field_rhythm",
            "wrong_field_range",
            "wrong_field_plane",
            "wrong_field_limit",
            "wrong_field_cold",
            "wrong_field_point",
            "wrong_field_travel",
            "wrong_branch_binding",
            "wrong_branch_magnetic",
            "wrong_branch_gravity",
            "wrong_branch_bulk",
            "wrong_branch_integer",
            "wrong_branch_orbit",
            "wrong_branch_chord",
            "wrong_branch_folded",
            "wrong_branch_generator",
            "wrong_branch_action",
            "wrong_branch_recoil",
            "wrong_branch_ratio",
            "wrong_branch_rank",
            "wrong_branch_phase",
            "wrong_branch_sieve",
            "wrong_dynamic_labels",
            "wrong_dynamic_partners",
            "wrong_dynamic_diagonal",
            "wrong_dynamic_lapse",
            "wrong_dynamic_sample",
            "wrong_beat_delay",
            "wrong_beat_timing",
            "wrong_beat_read",
            "wrong_light_width",
            "wrong_light_grid",
            "wrong_light_error",
            "wrong_metric_family",
            "wrong_metric_band",
            "wrong_metric_turn",
            "wrong_metric_travel",
            "wrong_metric_finite",
            "wrong_clock_carrier",
            "wrong_clock_point",
            "wrong_clock_curvature",
            "wrong_sign_bit",
            "wrong_sign_grid",
            "wrong_sign_fanout",
            "wrong_sign_crossing",
            "wrong_sign_prior",
            "wrong_sign_isotropic",
            "excluded_min_launch",
            "excluded_primitive_loss",
            "excluded_graph_size",
            "excluded_graph_cold",
            "excluded_graph_warm",
            "excluded_two_emit",
            "excluded_graph_panel",
            "pair_wrong_1",
            "pair_wrong_3",
            "pair_wrong_4",
            "pair_wrong_6",
            "pair_wrong_7",
            "variation_point",
            "variation_cold",
            "live_boundary",
            "live_anchor",
            "wing_local_repeat",
            "wing_transient",
            "wing_no_stock",
            "wing_pointwise",
            "typical_sync",
            "typical_probability",
            "typical_sparse",
            "typical_hot",
            "typical_clear",
            "local_variable",
            "local_near",
            "local_export",
            "local_multi",
            "local_fate",
            "decision_once",
            "decision_phase",
            "decision_fixed",
            "decision_rate",
            "motion_partial",
            "motion_chord",
            "motion_sparse",
            "motion_single",
            "front_exact",
            "front_strict",
            "front_prob",
            "front_inside",
            "front_slack",
            "ground_value",
            "ground_deadline",
            "ground_stationary",
            "ground_boundary",
            "ground_unsettled",
            "ground_local",
            "ground_generic",
            "quiet_forced",
            "quiet_floor",
            "quiet_analog",
            "quiet_norm",
            "last_large",
            "last_early",
            "last_equilibrium",
            "last_deadline",
            "clear_deadline",
            "clear_changed",
            "focus_premature",
            "focus_never",
            "turn_stronger",
            "turn_fixed",
            "shell_cosine",
            "shell_censored",
            "shell_weak",
            "shell_early",
            "margin_zero",
            "margin_unique",
            "price_unrestricted",
            "price_noearly",
            "price_swap",
            "phase_rank_short",
            "phase_rank_noisy",
            "phase_rank_global",
            "phase_rank_partial",
            "phase_split_precision",
            "phase_split_numeric",
            "phase_split_all",
            "phase_split_path",
            "phase_census_wide",
            "phase_census_amplitude",
            "phase_census_late",
            "phase_short_filter",
            "phase_filter_once",
            "phase_swap",
            "phase_iid",
            "phase_wide",
            "phase_finite",
            "phase_memory",
            "phase_fixed",
            "lasting_normscatter_graph",
            "lasting_normscatter_return",
            "lasting_normscatter_map",
            "lasting_normscatter_delay",
            "lasting_roughreset_weights",
            "lasting_travel_raw",
            "lasting_travel_all",
            "lasting_travel_late",
            "lasting_travel_gain",
            "lasting_flash_late",
            "lasting_flash_raw",
            "lasting_flash_spontaneous",
            "lasting_flash_memory",
            "lasting_flash_grid",
            "lasting_cut_weight",
            "lasting_cut_order",
            "lasting_cut_interference",
            "lasting_cut_late",
            "lasting_twins_swap",
            "lasting_twins_fixed",
            "lasting_twins_probe",
            "lasting_twins_echo",
            "lasting_pulse",
            "lasting_independent_only",
            "lasting_two_readers",
            "lasting_opposite",
            "lasting_convergence",
            "lasting_linear",
            "lasting_reverse_drift",
            "lasting_exact_echo",
            "lasting_closed",
            "lasting_universal",
            "lasting_impulse",
            "lasting_short",
            "lasting_reader",
            "lasting_fifth",
            "lasting_rounded",
            "lasting_probed",
            "lasting_late",
            "lasting_after",
            "lasting_noise",
            "lasting_finite",
            "lasting_recoil",
            "lasting_generic",
            "lasting_written",
            "tailmatch_across",
            "tailmatch_minimum",
            "tailmatch_permanent",
            "tailmatch_native",
            "rootcount_ring",
            "rootcount_dark",
            "pairedwrite_native",
            "pairedwrite_automatic",
            "pairedwrite_record",
            "pairedwrite_pins",
            "pairedwrite_leading",
            "tworates_early",
            "tworates_patch",
            "tworates_holes",
            "tworates_unequal",
            "farrelease_snapshot",
            "farrelease_vanishing",
            "farrelease_two_arms",
            "farrelease_fit",
            "farrelease_raw",
            "farrelease_retuned",
            "farrelease_large",
            "farrelease_finite",
            "sender_below",
            "sender_enough",
            "sender_tail",
            "sender_one_sign",
            "sender_fixed",
            "sender_short",
            "sender_split",
            "sender_tuned",
            "sender_wide",
            "sender_raw",
            "sender_blank",
            "sender_return",
            "sender_fate",
            "sender_single",
            "sender_other",
            "early_all",
            "early_raw",
            "early_again",
            "early_written",
            "angle_one",
            "angle_empty",
            "angle_uniform",
            "angle_all",
            "angle_replay",
            "angle_total",
            "angle_untuned",
            "entry_endpoint",
            "entry_reentry",
            "entry_rate",
            "entry_count",
            "entry_random",
            "entry_singular",
            "entry_restricted",
            "entry_emitted",
            "entry_global",
            "causal_replay",
            "causal_inward",
            "causal_sender",
            "causal_generic",
            "causal_truncated",
            "causal_cost",
            "causal_precision",
            "span_meet",
            "span_global",
            "span_prior",
            "span_null",
            "span_early",
            "span_charge",
            "stock_flat",
            "stock_c2_opp",
            "stock_one_base",
            "stock_echo",
            "stock_moment",
            "seam_pulse",
            "seam_joint",
            "seam_beam",
            "seam_finite",
            "seam_window",
            "seam_odd",
            "joint_all",
            "joint_cont",
            "joint_partial",
            "joint_corr",
            "joint_changed",
            "forced_scales",
            "forced_rays",
            "forced_joint",
            "forced_beam",
            "forced_discontinuous",
            "forced_even",
            "write_launch",
            "write_probe",
            "write_cross",
            "write_singular",
            "write_even",
            "write_fixed",
            "probe_zero",
            "probe_incoming",
            "probe_probability",
            "entry_beam",
            "entry_support",
            "entry_zero",
            "entry_probability",
            "settle_short",
            "settle_launch",
            "settle_uncapped",
            "tube_unbounded",
            "tube_scale",
            "tube_settle",
            "neutral_probe",
            "neutral_near",
            "neutral_decay",
            "retention_finite",
            "retention_center",
            "retention_moving",
            "retention_hot",
            "retention_box",
            "retention_retuned",
            "chart_box",
            "chart_c1",
            "chart_transient",
            "chart_curved",
            "fast_finite",
            "fast_irregular",
            "beat_native",
            "beat_unprojected",
            "beat_emitted",
            "couplededge_partial",
            "edgefield_finite",
            "edgefield_probe",
            "edgepower_total",
            "edgepower_finite",
            "edgepower_external",
            "anti_missing_norm",
            "slow_missing_norm",
            "snapshot_speed",
            "atom_subsequence",
            "strip_sample",
            "stock_window",
            "escape_fate",
            "drive_finite",
            "first_escape",
            "missing_incoming",
            "reservoir",
            "wrong_extension",
            "wrong_grade",
        ):
            self.assertEqual(r["checks"][name]["status"], "missing", name)
        self.assertEqual(r["checks"]["pair_local"]["status"], "survives")
        for t in (0, 4096):
            self.assertEqual(r["checks"][f"partner_{t}"]["status"], "survives")
        for key in (
            "port_quiet",
            "port_dark",
            "remote_dual",
            "launch_clock",
            "turn_clock_exact",
            "turn_phase_observed",
            "first_empty",
            "radius_9",
            "balanced_swap",
            "sign_port",
            "sign_writer",
            "joint_turnE",
            "joint_turnP",
            "joint_emitE",
            "joint_emitP",
            "strict_rank",
            "affine_free",
            "body_base",
            "active_blind_full",
            "active_development_full",
            "active_development_fixed_r",
        ):
            self.assertEqual(r["checks"][key]["status"], "survives")
        self.assertEqual(r["checks"]["phase_accuracy"]["status"], "survives")
        self.assertEqual(r["checks"]["graft_6144"]["status"], "survives")
        self.assertEqual(r["checks"]["ports"]["status"], "survives")
        self.assertEqual(r["checks"]["beat_nulls"]["status"], "survives")
        self.assertEqual(r["checks"]["beat_ten"]["status"], "survives")
        self.assertEqual(r["checks"]["beat_open"]["status"], "survives")
        self.assertEqual(r["checks"]["beat"]["status"], "survives")
        self.assertEqual(r["checks"]["class_export"]["status"], "survives")
        self.assertEqual(r["checks"]["reader_left"]["status"], "survives")
        self.assertEqual(r["checks"]["class_sign"]["status"], "survives")
        self.assertEqual(r["checks"]["velocity_sample"]["status"], "survives")
        self.assertEqual(r["checks"]["original"]["status"], "survives")
        self.assertEqual(r["checks"]["calibrated"]["status"], "survives")
        self.assertEqual(r["checks"]["energy"]["status"], "survives")
        self.assertEqual(r["checks"]["shunt"]["status"], "survives")
        self.assertEqual(r["checks"]["selection"]["status"], "survives")
        self.assertEqual(r["checks"]["vacuum"]["status"], "survives")
        self.assertEqual(r["checks"]["selected"]["status"], "survives")
        self.assertEqual(r["checks"]["sign"]["status"], "survives")
        self.assertEqual(r["at_least_11_in_list"]["survive"], ["11", "12", "14"])
        self.assertTrue(r["at_least_11_in_list"]["necessary"])
