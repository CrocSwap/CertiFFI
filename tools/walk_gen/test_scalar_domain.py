# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .encodings import Row
from .function_entry import emit_incoming
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Scalar


class DomainTests(unittest.TestCase):
    def render(self, *instructions):
        rows = [Row(31, "subImm", (1, 31, 31, 64, 0), "next", (1,)),
                Row(0, "bl", (3,), "call", (5, 2)),
                Row(1, "addImm", (1, 1, 31, 5, 0), "next", (3,))]
        for tag, fields in instructions:
            rows.append(Row(fields[-1], tag, fields, "next", (len(rows)+1,)))
        pc = len(rows)
        rows.extend((replace(rows[1], targets=(pc+3, pc+1)), Row(0, "ret", (), "indirect", ())))
        parent = FunctionSpec("parent", (), 64, ())
        buf = Buffer("data", 1, "n", "r", 1, capacity=40, active="n ≠ 0")
        child = FunctionSpec("child", (buf,), 16, ("x0",), scalars=(Scalar("n", 4, 32, "Allowed n"),))
        return emit_incoming(Schedule(parent, 80, ((pc,"child"),), (), (pc+1,)),
                             Schedule(child, 16, (), (), ()), rows)

    def test_literal_and_both_guards(self):
        code = self.render(("movz", (0, 0, 40, 4)))
        self.assertIn("(fun _ _ => x1) low4 (by unfold Allowed; decide +kernel)", code)
        self.assertNotIn("savedDomain", code)

    def test_saved_low_word(self):
        code = self.render(("orr", (0, 0, 21, 0, 31, 4)))
        self.assertIn("savedDomain4 : Allowed (WordResult.low r.regs.gpr[21]).toNat", code)
        self.assertIn("Allowed n → 21 + n ≤ 80", code)
        self.assertIn("(fun _ _ => x1) fit1 rfl domain4", code)

    def test_selection_needs_both_values(self):
        arm = ("movz", (0, 0, 23, 6))
        select = ("csel", (0, 6, 0, 7, 19))
        move = ("orr", (0, 0, 19, 0, 31, 4))
        code = self.render(arm, ("movz", (0, 0, 40, 7)), select, move)
        self.assertIn("then WordResult.low g[7] else WordResult.low g[6]", code)
        self.assertIn("split <;> unfold Allowed <;> decide +kernel", code)
        self.assertNotIn("savedDomain", code)
        with self.assertRaisesRegex(ValueError, "expected CSEL"):
            self.render(arm, arm, select, move)
        with self.assertRaisesRegex(ValueError, "expected W MOV"):
            self.render(("orr", (0, 0, 21, 3, 31, 4)))


class MaskedIndexTests(unittest.TestCase):
    def render(self, fields, domain="digit < 8", tag="andImm"):
        from .emit_block import BasicBlock
        from .scalar_domain import masked_index
        row = Row(fields[-1], tag, fields, "next", (1,))
        return masked_index([row], BasicBlock(0, 0, 1, "fall"), Scalar("digit", 6, 64, domain))

    def test_strict_bound_from_mask(self):
        params, code = self.render((1, 1, 0, 2, 11, 6))
        self.assertEqual(params, "")
        self.assertIn("(snap.g[6].extractLsb' 0 64).toNat < 8", code)
        self.assertIn("Nat.lt_of_le_of_lt Nat.and_le_right hm", code)
        self.assertIn("g[11] &&& m", code)
        self.assertIn("exact masked _ _ (by decide) _ (by decide +kernel)", code)

    def test_reject_overflow_and_wrong_producer(self):
        with self.assertRaisesRegex(ValueError, "exceeds"):
            self.render((1, 1, 0, 2, 11, 6), "digit < 7")
        for fields in [(1, 1, 1, 2, 11, 6), (0, 0, 0, 2, 11, 6), (1, 1, 0, 2, 11, 5)]:
            with self.assertRaisesRegex(ValueError, "unrotated"):
                self.render(fields)
        with self.assertRaisesRegex(ValueError, "final X AND"):
            self.render((1, 1, 0, 2, 11, 6), tag="orrImm")
        with self.assertRaisesRegex(ValueError, "strict scalar bound"):
            self.render((1, 1, 0, 2, 11, 6), "other < 8")
