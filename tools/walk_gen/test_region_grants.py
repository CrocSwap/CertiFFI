# SPDX-License-Identifier: Apache-2.0
"""Synthetic caller slices, with no linked input data."""
from dataclasses import replace
import unittest

from .encodings import Row
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Loop, Scalar
from .region_grants import Subcall, render_grants
from .region_windows import Window


class GrantTests(unittest.TestCase):
    def setUp(self):
        outer = Buffer("stream", 1, "n", "rw", 1, active="flag ≠ 0", capacity=96)
        p = FunctionSpec("ct_parent", (outer,), 32, ("stream",),
                         (Scalar("n", 2, 32), Scalar("flag", 3, 32)), (Loop(1, "n", "inv"),))
        q = FunctionSpec("ct_child", (Buffer("data", 1, 4, "rw", 1),), 16, ("data",))
        self.parent = Schedule(p, 48, ((2, q.symbol),), (), ())
        self.child = Schedule(q, 16, (), (), ())
        self.rows = (Row(0, "subImm", (1, 31, 31, 32, 0), "next", (1,)),
                     Row(0, "addImm", (1, 1, 1, 4, 0), "next", (2,)),
                     Row(0, "bl", (1,), "call", (5, 3)),
                     Row(0, "addImm", (1, 1, 1, 8, 0), "next", (4,)),
                     Row(0, "condBranch", (0, 1), "branch", (1, 5)))
        self.windows = {"scratch": Window("c.stack", 16, 16, True),
                        "dst": Window("c.dst", 4, 1, True, "c.live")}
        self.sources = {"scratch": None, "dst": "data"}

    def emit(self, **kwargs):
        return render_grants(self.parent, self.child, self.rows, "Test.Region",
                             self.windows, self.sources, **kwargs)

    def test_dynamic_bias_and_guards(self):
        text = self.emit()
        self.assertIn("theorem ofReady", text)
        self.assertIn("theorem atCall2", text)
        self.assertIn("(fit_dst : (c.live) → (4 + 8 * idx1) + (4) ≤ (a.x2.toNat))", text)
        self.assertIn("(active_dst : (c.live) → (a.x3.toNat ≠ 0))", text)
        self.assertIn("h.span1 (active_dst live) (by have bound := (fit_dst live); omega)", text)
        self.assertIn("h.writeSlice1 (active_dst live)", text)
        self.assertIn("h.budget.write (0 + j) k", text)

    def test_original_anchor(self):
        binding = Subcall("Trial.Sub", "Trial", "{s₀ : State} {t : StateSnap}", "sub s₀ t",
                          {"scratch": "t.sp - 16#64", "dst": "t.g[1]"}, "sub")
        text = self.emit(subcall=binding)
        standalone, linked = text.split("theorem atCall2")
        self.assertIn("h.budget.write", standalone)
        self.assertIn("CtParent.Ready E P a parentState", linked)
        self.assertNotIn("CtParent.Ready E P a s₀", linked)
        self.assertIn("budget_scratch : ByteBudget E s₀ (t.sp - 16#64) 16", linked)
        self.assertIn("(budget_scratch).write j k hk", linked)
        self.assertIn("write_dst : ((sub s₀ t).live) → ∀ j k", linked)
        self.assertIn("WriteNormalOK E s₀ ((t.g[1]) + BitVec.ofNat 64 j) k", linked)
        self.assertIn("write_dst live j k hk", linked)
        self.assertIn("h.span1 (active_dst live)", linked)
        self.assertNotIn("h.budget", linked)
        self.assertNotIn("h.writeSlice", linked)
        self.assertIn("RegionWindows E P (sub s₀ t)", text)
        self.assertIn("((sub s₀ t).live) → t.g[1] =", text)
        self.assertIn("CtChild.Ready E P a c.s₀", text)

    def test_bad_windows(self):
        for win in (Window("c.dst", 8, 1), Window("c.dst", 4, 4), Window("c.dst", 0, 1)):
            with self.assertRaises(ValueError):
                self.windows["dst"] = win
                self.emit()

    def test_no_extra_permissions(self):
        p = self.parent.spec
        self.parent = replace(self.parent, spec=replace(p, buffers=(replace(p.buffers[0], mode="r"),),
                                                         result=("x0",)))
        with self.assertRaisesRegex(ValueError, "read-only parent"):
            self.emit()

    def test_bad_stack_and_inventory(self):
        self.parent = replace(self.parent, depth=32)
        with self.assertRaisesRegex(ValueError, "stack budget"):
            self.emit()
        del self.sources["dst"]
        with self.assertRaisesRegex(ValueError, "window sources"):
            self.emit()
