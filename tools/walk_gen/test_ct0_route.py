# SPDX-License-Identifier: Apache-2.0
"""Synthetic control graphs for the linked CT0 schedule generator."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen.ct0_route import (Listing, Schedule, analyze, bits, immediate, listings,
                                render_routes, successors)
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS


def rows(*words):
    return tuple(decode("sample", k, w, ALL_ENCODINGS, True) for k, w in enumerate(words))


RET = 0xD65F03C0
BL = 0x94000008
COPY = rows(0x71000463, 0x38401424, 0x38001444, 0x54FFFFA1, RET)


def fixture():
    return {"functions": [
        {"name": "ct_test", "words": [
            {"word": BL, "relocs": [{"type": "R_AARCH64_CALL26", "target": "ct_child"}]},
            {"word": RET}]},
        {"name": "ct_child", "words": [{"word": 0xF9400023}, {"word": RET}]}]}


class TestRoutes(unittest.TestCase):
    def test_leaf(self):
        # mov x3, x0 followed by ldr x4, [x3]
        fn = Listing("Test", rows(0xAA0003E3, 0xF9400064, RET), {})
        plan = analyze({"test": fn})["test"]
        self.assertEqual(plan.public[0], {0, 30})
        self.assertEqual(plan.restore[0], {3})
        self.assertEqual(plan.middle[0], {0, 30})
        self.assertEqual(plan.public[1], {3, 30})
        self.assertEqual(plan.public[-1], {30})

    def test_load_alias(self):
        plan = analyze({"test": Listing("Test", rows(0xF9400063, RET), {})})["test"]
        self.assertIn(3, plan.public[0])
        self.assertNotIn(3, plan.middle[0])
        self.assertNotIn(3, plan.public[1])

    def test_branch_loop_fixed_point(self):
        plan = analyze({"test": Listing("Test", COPY, {})})["test"]
        self.assertEqual(plan.public[0], {1, 2, 3, 30})
        self.assertEqual(plan.restore[0], {3})
        self.assertEqual(plan.middle[0], {1, 2, 30})
        self.assertEqual(plan.public[3], plan.public[0])
        self.assertEqual(plan.public[4], {30})
        self.assertNotIn(4, plan.public[2])

    def test_count_and_labels(self):
        table = listings(fixture())
        sched = Schedule(table)
        self.assertEqual(sched.cycles("ct_test"), 4)
        self.assertEqual(sched.costs("ct_test"), {0: 2})
        plan = analyze(table)["ct_test"]
        self.assertEqual(plan.entry[0], {1, 30})
        self.assertEqual(plan.public[0], {1, 30})

    def test_output(self):
        data = fixture()
        src = render_routes(data)
        self.assertEqual(src, render_routes(data))
        self.assertEqual(len(src), 4)
        self.assertIn("CtTestDecode.span0_2_encoded", src["CtTestRoute"])
        self.assertIn("CT0Assembly.ofTimed", src["CtTestRoute"])
        self.assertIn("CtChild.listing", src["CtTestRoute"])
        self.assertIn("CT0Decode.span", src["CtTestDecode"])

    def test_multi_child_dispatch(self):
        data = fixture()
        data["functions"].append({"name": "ct_other", "words": [{"word": RET}]})
        words = data["functions"][0]["words"]
        words[1:1] = [{"word": 0xAA0003E3} for _ in range(126)]
        words.insert(-1, {"word": BL, "relocs": [
            {"type": "R_AARCH64_CALL26", "target": "ct_other"}]})
        src = render_routes(data)["CtTestRoute"]
        self.assertIn("def calleeById : Nat → Text\n  | 0 => CtChild.listing\n"
                      "  | _ => CtOther.listing", src)
        self.assertIn("def callee (k : Nat) : Text := calleeById (childId k)", src)
        self.assertNotIn("match childId", src)

    def test_call_checks(self):
        for target, word in (("unknown", BL), ("ct_child", 0x94000000), ("ct_test", BL)):
            data = fixture()
            site = data["functions"][0]["words"][0]
            site["relocs"][0]["target"] = target
            site["word"] = word
            with self.assertRaises(ValueError):
                analyze(listings(data))
        data = fixture()
        words = data["functions"][0]["words"]
        words.insert(0, words[0])
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            listings(data)

    def test_lengths_and_args(self):
        table = {"ct_table_select": Listing("Test", COPY, {})}
        self.assertEqual(Schedule(table).cycles("ct_table_select"), 61)
        self.assertEqual(immediate(rows(0x528000A2, BL), 1, 2), 5)
        with self.assertRaisesRegex(ValueError, "missing"):
            immediate(rows(BL), 0, 2)

    def test_unhandled_control(self):
        with self.assertRaisesRegex(ValueError, "unexpected loops"):
            Schedule({"test": Listing("Test", COPY, {})}).path("test")
        with self.assertRaises(ValueError):
            successors(rows(0x14000007)[0], 2)
        with self.assertRaises(ValueError):
            successors(rows(0xD65F0000)[0], 2)
        with self.assertRaises(ValueError):
            bits({31})
