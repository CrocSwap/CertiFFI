# SPDX-License-Identifier: Apache-2.0
"""Synthetic CT0 branch descriptions."""
import unittest

from .ct0_branches import Controls, Counter, render_branches
from .encodings import Row
from .function_spec import FunctionSpec, Loop, Scalar


class BranchTests(unittest.TestCase):
    def setUp(self):
        self.spec = FunctionSpec("test", (), 0, ("x0",), scalars=(Scalar("n", 1, 32),),
                                 loops=(Loop(1, "n", "inv"),))
        self.rows = (Row(0, "cbz", (0, 3, 1), "branch", (3, 1)),
                     Row(0, "subsImm", (0, 4, 4, 1, 0), "next", (2,)),
                     Row(0, "condBranch", (0, 1), "branch", (1, 3)),
                     Row(0, "ret", (30,), "indirect", ()))

    def test_count(self):
        controls = Controls((("n", 1),), (Counter(1, 4, 1),))
        text, gaps = render_branches(self.spec, self.rows, controls)
        self.assertFalse(gaps)
        self.assertIn("gpr[1].extractLsb' 0 32", text)
        self.assertIn("nzcv32 true op2 (BitVec.ofNat 32 (i + 1))", text)
        self.assertIn("runs.atVisit", text)
        self.assertIn("theorem recorded2", text)

    def test_private_by_default(self):
        text, gaps = render_branches(self.spec, self.rows, Controls())
        self.assertEqual(set(gaps), {0, 2})
        self.assertNotIn("theorem", text)

    def test_no_flags_from_taken_bit(self):
        text, gaps = render_branches(self.spec, self.rows, Controls(flags=(2,)))
        self.assertEqual(set(gaps), {0})
        self.assertIn("Prefix I n (flagsMatch (some fl))", text)
        self.assertNotIn("condHolds", text)

    def test_widening_and_nonzero(self):
        for sf in (0, 1):
            row = Row(0, "cbnz", (sf, 3, 1), "branch", (3, 1))
            text, gaps = render_branches(self.spec, (row, *self.rows[1:]),
                                         Controls((("n", 1),)))
            self.assertIn(0, gaps)
            self.assertEqual("!(cbzIsZero" in text, sf == 0)
            self.assertEqual("change (!(" in text, sf == 0)

    def test_changed_control(self):
        for controls in (Controls((("other", 1),)), Controls(counters=(Counter(1, 3, 1),)),
                         Controls(flags=(0,)), Controls(counters=(Counter(2, 4, 0),))):
            with self.assertRaises(ValueError):
                render_branches(self.spec, self.rows, controls)

    def test_no_tracing_through_calls_or_joins(self):
        for intervening in (Row(0, "bl", (0,), "call", (0, 3)),
                            Row(0, "andsShift", (), "next", (3,))):
            rows = (self.rows[1], intervening, *self.rows[2:])
            _, gaps = render_branches(self.spec, rows, Controls((("n", 4),)))
            self.assertIn(2, gaps)
        # The incoming edge skips the flag setter.
        rows = (Row(0, "cbz", (0, 2, 1), "branch", (2, 1)), *self.rows[1:])
        _, gaps = render_branches(self.spec, rows, Controls((("n", 4),)))
        self.assertIn(2, gaps)
