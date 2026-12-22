# SPDX-License-Identifier: Apache-2.0
"""Synthetic accesses between two returning children."""
import unittest
from .encodings import Row
from .function_prefix import fields_for
from .function_resume import resume_block
from .function_schedule import Schedule, split_basic_blocks
from .function_spec import Buffer, FunctionSpec


class ResumeTests(unittest.TestCase):
    def render(self, ops, mode="rw"):
        rows = [Row(0,"stpPre",(1,120,30,31,29),"next",(1,)),
                Row(19,"orr",(1,0,0,0,31,19),"next",(2,)),
                Row(0,"bl",(1,),"call",(3,3))]
        for tag, fields in ops:
            rows.append(Row(fields[-1],tag,fields,"next",(len(rows)+1,)))
        pc = len(rows)
        rows.extend([Row(0,"bl",(1,),"call",(pc+1,pc+1)),
                     Row(0,"ldpPost",(1,8,30,31,29),"next",(pc+2,)),
                     Row(0,"ret",(30,),"indirect",())])
        spec = FunctionSpec("ct_example",(Buffer("buf",0,32,mode,8),),64,("buf",))
        plan = Schedule(spec,96,((2,"child"),(pc,"child")),
                        tuple(split_basic_blocks(rows)),(pc+2,))
        return resume_block(plan, plan.blocks[1], rows, {19:(1,"p0")}, fields_for(plan,rows,0))

    def test_scalar_store_uses_current_permission(self):
        text, loads = self.render([("strU",(1,3,19,4))])
        self.assertEqual(loads,"")
        for term in ("carryWrite (h.writeSlice0 24 8 (by decide)) live.walk",
                     "w3.toWriteOK", "exact w3)", "h.apart0.swap.subwindows",
                     "apply Spill.keep", "exact live.saved.slot0", "seg1Body"):
            self.assertIn(term,text)

    def test_current_bytes_after_store(self):
        text, loads = self.render([("ldp",(1,0,7,19,6)), ("stp",(1,2,7,31,6)),
                                   ("ldrU",(1,2,31,9)), ("ldp",(1,2,11,19,10))])
        self.assertEqual(loads,"lo_3 hi_3 d_5 lo_6 hi_6")
        self.assertIn("h.budget.write 48 16",text)
        self.assertIn("Apart.slices h.frame 48 32",text)
        self.assertIn("Filled P (b1_V_5 base g sp fl V lo_3 hi_3 0#64 0#64 0#64)",text)
        self.assertEqual(text.count("apply Filled.patchAt"),3)
        self.assertIn("live.mem.normal",text)
        self.assertIn("Persistent.Live.ofSnapshot",text)

    def test_loaded_clobber_outside_saved_anchors(self):
        text, _ = self.render([("ldrU",(1,1,19,22))])
        self.assertIn("22 ≠ i",text)
        self.assertIn("live.sp live.saved",text)
        with self.assertRaisesRegex(ValueError, "clobbered anchor"):
            self.render([("ldp",(1,2,19,31,8))])

    def test_invalid_write(self):
        for ops, mode, why in [([("strU",(1,1,19,5))],"r","read-only"),
                               ([("stp",(1,3,9,19,8))],"rw","invalid live"),
                               ([("stp",(1,1,5,31,4))],"rw","overlaps"),
                               ([("strU",(1,8,31,5))],"rw","outside caller")]:
            with self.assertRaisesRegex(ValueError,why):
                self.render(ops,mode)
