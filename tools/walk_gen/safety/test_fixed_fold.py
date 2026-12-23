# SPDX-License-Identifier: Apache-2.0
"""Decoded fixed-size arrays. The model follows memory order, not store order."""
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS, compose
from .fixed_fold import Fixed, analyze, emit, emit_reduction
from .loop_skeleton import Unsupported


def plan(ops, reg=0):
    p = compose(listing(*ops, ("ret", 30), encodings=ENCODINGS), inputs={reg: "ptr"})
    return analyze(p, Fixed(reg, 4, 4))


def pairs(base):
    return [("ldp", 0, 0, 9, base, 8), ("ldp", 0, 2, 10, base, 11),
            ("stp", 0, 2, 10, base, 11), ("stp", 0, 0, 9, base, 8)]


class FixedTests(unittest.TestCase):
    def test_pair_order(self):
        for reg in (0, 6):
            p = plan(pairs(reg), reg)
            self.assertEqual(p.stores, ((3, 8), (3, 9), (2, 11), (2, 10)))
            text = emit(p, "Check")
            self.assertIn("effect3.1.keep", text)
            self.assertIn("KitStp.stpLEW_hi", text)
            self.assertIn("WordOutput", text)

    def test_scalars(self):
        p = plan([("ldrU", 0, i, 0, i+4) for i in range(4)] +
                 [("strU", 0, i, 0, i+4) for i in reversed(range(4))])
        self.assertEqual(p.stores, ((7, 4), (6, 5), (5, 6), (4, 7)))
        self.assertIn("extendFrame frame6", emit(p, "Check"))

    def test_incomplete_repeated_or_outside(self):
        ops = pairs(0)
        for last in ([], [ops[2]], [("stp", 0, 3, 9, 0, 8)], [("stp", 0, -1, 9, 0, 8)]):
            with self.assertRaises(Unsupported):
                plan(ops[:-1] + last)

    def test_reload(self):
        ops = pairs(0)
        with self.assertRaisesRegex(Unsupported, "live view"):
            plan(ops[:3] + [ops[0], ops[3]])

    def test_fixed_shape(self):
        p = plan(pairs(0))
        abi = "⟨[.rw 32 0 (.fixed 4)], .void, .single, 0⟩"
        text = emit_reduction(p, abi)
        for part in ("FixedLoop.Done s (f xs)", "FixedLoop.scope s", "FixedLoop.Input E s xs",
                     "xs.length = 4 → FixedLoop.model xs = f xs", "Recorded plan E"):
            self.assertIn(part, text)
        for bad in [abi.replace(".rw", ".ro"), abi.replace("32", "64"),
                    abi.replace("fixed 4", "fixed 3"), abi.replace("32 0", "32 1"),
                    abi.replace(".void", ".ptr 0 0")]:
            with self.assertRaisesRegex(Unsupported, "four writable"):
                emit_reduction(p, bad)
