# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest

from .record_children import Child, Children, emit_children


class ChildrenTests(unittest.TestCase):
    def setUp(self):
        self.plan = Obj(spec=Obj(symbol="ct_outer"), calls=((1,"ct_inner"),))
        self.rows = [None,Obj(tag="bl",fields=(11,))]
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
        self.rows[1].tag = "b"
        with self.assertRaises(ValueError):
            emit_children(self.plan, self.rows, self.data)
