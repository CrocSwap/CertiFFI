# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .function_schedule import Schedule
from .emit_block import BasicBlock
from .encodings import Row
from .function_spec import FunctionSpec
from .record_flow import Flow, emit_flow


SRC = """@[expose] public noncomputable section
namespace Example
theorem test (im : Image E base) :
    Contract E p q (holds c.s₀ A) (holds c.s₀ B) := by
  apply fromHolds
  intro t h
  exact establish (block2_taken E im.good im.det c.s₀ base t.g ok) post
theorem visit (im : Image E base)
    (more : i < n → Contract E q r (holds c.s₀ B) (holds c.s₀ D)) :
    Contract E p r (holds c.s₀ A) (holds c.s₀ D) := by
  exact Contract.seq (test im) (more lt)
theorem leave (im : Image E base) :
    Contract E p next (holds c.s₀ A) (holds c.s₀ D) := by
  exact Contract.seq (visit im loop) (returnThroughLR im.good im.det ret next low lr forget)
end Example
end
"""


class FlowTests(unittest.TestCase):
    def setUp(self):
        rows = (Row(0, "ldrU", (1, 0, 31, 1), "next", (1,)),)
        self.plan = Schedule(FunctionSpec("ct_example", (), 64, ()), 80, (),
                             (BasicBlock(2, 0, 1, "fall"),), (31,), rows)
        self.flow = Flow({"Example.Flow": SRC}, "h.sp", "c.sp")

    def test_threads_exact_anchor_and_frame_through_callback(self):
        text = emit_flow(self.plan, self.flow)["Flow"]
        self.assertEqual(text.count("(ctx : Scope plan E P c.s₀ base)"), 3)
        self.assertEqual(text.count("(frame : SpanAt P c.sp 64 16)"), 3)
        self.assertIn("Scope.block2_taken E im.good im.det c.s₀ base t.g ok ctx (by rw [h.sp]; exact frame)", text)
        self.assertIn("more : i < n → RecordedContract plan E P q r", text)
        self.assertIn("RecordedContract.seq (recorded_test ctx frame im) (more lt)", text)
        self.assertIn("recorded_visit ctx frame im loop", text)
        self.assertIn("RecordedContract.returnThroughLR im.good im.det (ctx.rows 31 (by decide))", text)

    def test_no_spurious_span(self):
        text = emit_flow(replace(self.plan, blocks=()), self.flow)["Flow"]
        self.assertIn("recorded_visit ctx im loop", text)
        self.assertNotIn("SpanAt", text)

    def test_reject_bad_sources(self):
        for src, reason in [(SRC.replace("holds c.s₀ B", "holds other B"), "anchor"),
                            (SRC.replace("returnThroughLR ", "otherRet "), "placed RET"),
                            (SRC.replace("block2_taken", "block3_fall"), "unused frame"),
                            (SRC.replace("(block2_taken E", "(block2_taken X"), "unlifted block")]:
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                emit_flow(self.plan, replace(self.flow, sources={"Example.Flow": src}))
        with self.assertRaisesRegex(ValueError, "one framed return"):
            emit_flow(replace(self.plan, returns=(31, 32)), self.flow)

    def test_snapshot_call_preserves_scope(self):
        src = SRC.replace("(im : Image E base) :", "(im : Image E base) (site : WorkCall E pc t) :", 1)
        src = src.replace("  apply fromHolds", "  unfold WorkCall at site\n  apply fromHolds")
        flow = replace(self.flow, sources={"Demo": src}, calls=(("Sites", "WorkCall"),))
        text = emit_flow(self.plan, flow)["Flow"]
        self.assertIn(".Standalone.CtExampleSites\n", text)
        self.assertIn("(site : RecordedWorkCall plan E P pc t)", text)
        self.assertIn("unfold RecordedWorkCall at site", text)
        with self.assertRaisesRegex(ValueError, "unused flow call"):
            emit_flow(self.plan, replace(flow, calls=(("Sites", "UnknownCall"),)))
