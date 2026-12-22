# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from unittest import TestCase

from .function_schedule import Schedule
from .function_spec import FunctionSpec
from .record_assembly import Assembly, emit_assembly


SOURCE = """@[expose] public noncomputable section
namespace Example
structure Sites (E : Env) (base : BitVec 64) (c : Call) : Prop where
  work : ∀ v, Args c v → WorkCall E (pcAt base 7) c.s₀ v

theorem cycle (im : Image E base) (s : Sites E base c) :
    Contract E x y (holds c.s₀ A) (holds c.s₀ B) := by
  exact Contract.seq (enter im) (invoke im s.work)
theorem close (im : Image E base) (b : Bodies E base c) :
    Contract E x z (holds c.s₀ A) (holds c.s₀ C) :=
  Contract.seq (wrap im facts b) (leave im)
end Example
end
"""


class AssemblyTests(TestCase):
    def setUp(self):
        self.plan = Schedule(FunctionSpec("ct_example", (), 32, ()), 64, (), (), (20,))
        self.asm = Assembly({"Example": SOURCE}, ("cycle", "close"), {
            "ctx": ("enter",), "ctx children": ("invoke",), "ctx frame": ("leave",),
            "ctx frame children": ("cycle", "close"),
        }, "ChildRuns plan E P base c", "", ("wrap im facts b", "cycle im b"))

    def test_retain_actual_site_and_return(self):
        src = emit_assembly(self.plan, self.asm, "c.sp")
        self.assertIn("RecordedWorkCall plan E P (pcAt base 7) c.s₀ v", src)
        self.assertIn("recorded_invoke ctx children im s.work", src)
        self.assertIn("recorded_cycle ctx frame children im b", src)
        self.assertIn("recorded_leave ctx frame im", src)
        self.assertIn("(b : RecordedSites plan E P base c)", src)
        self.assertNotIn("wrap im", src)

    def test_fail_closed_on_missing_dependency(self):
        for spec in (replace(self.asm, select=("missing",)),
                     replace(self.asm, wrapper=("other", "cycle im b")),
                     replace(self.asm, calls=dict(self.asm.calls, ctx=("enter", "unused"))),
                     replace(self.asm, sources={"Example": SOURCE.replace("WorkCall E", "Work E")})):
            with self.assertRaises(ValueError):
                emit_assembly(self.plan, spec, "c.sp")
