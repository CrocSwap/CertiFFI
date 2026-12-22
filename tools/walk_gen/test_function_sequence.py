# SPDX-License-Identifier: Apache-2.0
"""Check preservation and rejection using synthetic call rows."""
from dataclasses import replace
import unittest

from .emit_block import BasicBlock
from .encodings import Row
from .function_schedule import Schedule
from .function_sequence import emit_sequence, saved_arguments
from .function_spec import Buffer, FunctionSpec, Scalar


def mov(dst, src):
    return Row(dst, "orr", (1, 0, src, 0, 31, dst), "next", ())


class SequenceTests(unittest.TestCase):
    def setUp(self):
        fields = (Buffer("out", 0, 32, "rw", 8), Buffer("arg", 1, 32, "r", 8))
        flags = (Scalar("control", 2, 64),)
        spec = FunctionSpec("ct_parent", fields, 48, ("out",), scalars=flags)
        child = replace(spec, symbol="ct_child", frame=0)
        self.blocks = (BasicBlock(0, 0, 4, "fall"), BasicBlock(1, 5, 8, "fall"))
        self.plan = Schedule(spec, 48, ((4,"ct_child"), (8,"ct_child")), self.blocks, (10,))
        self.plans = {"ct_child": Schedule(child, 0, (), (), (3,))}
        self.rows = [Row(29, "stpPre", (1,122,30,31,29), "next", ()),
                     mov(24, 1), mov(25, 2), mov(26, 0), Row(0,"bl",(0,),"call",()),
                     mov(0, 26), mov(1, 24), mov(2, 25), Row(0,"bl",(0,),"call",()),
                     Row(29,"ldpPost",(1,6,30,31,29),"next",()), Row(30,"ret",(30,),"indirect",())]

    def test_carries_actual_operands_through_both_returns(self):
        text = emit_sequence(self.plan, self.plans, self.rows)
        self.assertEqual(saved_arguments(self.plan.spec, self.rows, 4),
                         {24:(1,"p1"),25:(2,"x2"),26:(3,"p0")})
        for term in ("initRegs h b", "Spills.save", "reg26 live", "reg24 live", "reg25 live",
                     "seg1Body E good det r r", "Persistent.resume_4", "Persistent.resume_8",
                     "step8 k good det code h rows rowsCtChild live4 at4", "log4.append log8"):
            self.assertIn(term, text)
        self.assertEqual(text.count("Standalone.CtChild.internalReturn"), 2)
        self.assertNotIn("Standalone.safe", text)

    def test_calls_isolated_return_for_every_site(self):
        text = emit_sequence(self.plan, self.plans, self.rows, isolated_leaves={"ct_child"})
        self.assertEqual(text.count("Standalone.CtChild.LiveLeaf.internalReturn"), 2)
        self.assertNotIn("Standalone.CtChild.internalReturn", text)

    def test_rejects_wrong_saved_value(self):
        self.rows[2] = mov(25, 1)
        with self.assertRaisesRegex(ValueError, "forwarded word"):
            emit_sequence(self.plan, self.plans, self.rows)

    def test_rejects_register_clobber(self):
        self.rows[5] = mov(26, 26)
        with self.assertRaises(ValueError):
            emit_sequence(self.plan, self.plans, self.rows)

    def test_rejects_uncovered_gap(self):
        cases = (replace(self.plan, calls=self.plan.calls[1:]),
                 replace(self.plan, blocks=(self.blocks[0],BasicBlock(1,6,8,"fall"))))
        for plan in cases:
            with self.assertRaisesRegex(ValueError, "nonlinear"):
                emit_sequence(plan, self.plans, self.rows)

    def test_loaded_saved_pointer(self):
        pair = Row(8, "ldp", (1, 0, 9, 1, 8), "next", ())
        alloc = Row(31, "subImm", (1,31,31,48,0), "next", ())
        rows = [alloc, pair, mov(19, 0), pair, *self.rows[4:]]
        plan = replace(self.plan, calls=self.plan.calls[:1], blocks=self.blocks[:1])
        child = self.plans["ct_child"]
        plans = {"ct_child": replace(child, spec=replace(child.spec, scalars=()))}
        text = emit_sequence(plan, plans, rows)
        for token in ("initRegs h b lo_1 hi_1 lo_3 hi_3", "Spills.save", "reg19",
                      "subImm_sp_val", "snap,log,fill⟩"):
            self.assertIn(token, text)
        for fields in ((1,0,19,1,8), (1,0,9,1,19)):
            rows[3] = replace(pair, fields=fields)
            with self.assertRaisesRegex(ValueError, "no saved"):
                saved_arguments(plan.spec, rows, 4)
