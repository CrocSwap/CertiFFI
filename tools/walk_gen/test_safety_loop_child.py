# SPDX-License-Identifier: Apache-2.0
"""Check the counted call interface with a different owner and selector register."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from .program import Program
from .safety.loop_child import CountedChild, LoopInterface, emit


class ChildTests(unittest.TestCase):
    def setUp(self):
        self.interface = LoopInterface(Program("CertiFFI.Programs.Sample"), "Index.Map", "audit")
        caller = SimpleNamespace(symbol="scan", scalars=(SimpleNamespace(reg=7),))
        callee = SimpleNamespace(symbol="read_slot")
        self.specs = (caller, callee)
        self.plans = {
            caller.symbol: SimpleNamespace(spec=caller, calls=((2, callee.symbol),),
                                           rows=(None, None, None, "resume")),
            callee.symbol: SimpleNamespace(spec=callee, calls=(), depth=16),
        }
        self.row = dict(caller=0, target=1, word=2, depth=16, count=4, args=[dict(stride=8)])

    def bind(self, row, child, parent):
        self.assertIs(child, self.plans["read_slot"])
        self.assertIs(parent, self.plans["scan"])
        self.assertEqual(row, self.row)
        return "projected", "exact binding"

    def counted(self, plan, child, owner, word, following, placed):
        self.assertIs(plan, self.plans["read_slot"])
        self.assertEqual((child, owner, word, following), ("ReadSlot", "Scan", 2, "resume"))
        self.assertEqual(placed, "(omit0_2_1 hc Shared.args).planAt")
        return CountedChild("Segment", "", "returned a d", "  exact proof")

    def test_binding(self):
        for iface in (self.interface, replace(self.interface, child_imports=("Support.Link",),
                                              child_opens=("Support",))):
            text = emit(iface, self.row, self.plans, self.specs, bind=self.bind, counted=self.counted)
            for term in ("CertiFFI.Programs.Sample.", "Standalone.ReadSlotSegment", "c : Index.Map",
                         "audit c", "loopCtx0 z.x7 i", "projected", "exact binding", "returned a d",
                         "exact proof", "Assembly.visitCounted"):
                self.assertIn(term, text)
            self.assertEqual("public import Support.Link" in text, bool(iface.child_imports))
            self.assertEqual("open Support\n" in text, bool(iface.child_opens))

    def test_stale_bindings_stop_before_rendering(self):
        for patch in (dict(depth=32), dict(word=1), dict(count=None), dict(args=[dict(stride=0)])):
            with self.subTest(patch=patch), self.assertRaisesRegex(ValueError, "stale loop|iteration context"):
                emit(self.interface, self.row | patch, self.plans, self.specs,
                     bind=self.fail, counted=self.fail)
