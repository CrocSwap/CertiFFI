# SPDX-License-Identifier: Apache-2.0
from .function_schedule import Schedule
from .function_spec import FunctionSpec
from .encodings import Row
import unittest

from .record_children import Child, Children, emit_children


class ChildrenTests(unittest.TestCase):
    def setUp(self):
        self.plan = Schedule(FunctionSpec("ct_outer", (), 16, ()), 16, ((1,"ct_inner"),), (), (2,))
        self.rows = [Row(0, "nop", (), "next", (1,)), Row(0, "bl", (11,), "call", (12,2)),
                     Row(0, "ret", (30,), "indirect", ())]
        src = """@[expose] public noncomputable section
namespace Outer
theorem use (im : Image E base) (h : Args c t) :
    Contract E (pcAt base 1) (pcAt base 2) (atSnap c.s₀ t) (holds c.s₀ Q) := by
  exact f (pcAt base 1)
end Outer
end"""
        self.data = Children({"Outer": src}, "Outer", "(c : Call)", {
            1: Child("use", "base", "t", "∀ t, Args c t", "t h", "R", "proj post")})

    def test_segment(self):
        text = emit_children(self.plan, self.rows, self.data)["Children"]
        self.assertIn("Gen.CtInnerBlocks.pcAt base 0", text)
        self.assertIn("BlPost u v' 11#26", text)
        self.assertIn("atSnap c.s₀ (linked (pcAt base 1) t) v'", text)
        self.assertIn("RecordedContract.snapshotCallAt", text)
        self.assertIn("ctx.rows 1", text)
        self.assertIn("u,proj post,atU", text)

    def test_wrong_opcode(self):
        self.rows[1] = Row(0, "b", (11,), "jump", (12,))
        with self.assertRaises(ValueError):
            emit_children(self.plan, self.rows, self.data)
