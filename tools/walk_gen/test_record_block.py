# SPDX-License-Identifier: Apache-2.0
"""Synthetic snapshots and branch targets for the recorded edge generator."""
from types import SimpleNamespace
import unittest

from .emit_block import split_basic_blocks
from .encodings import Row
from .record_block import emit_recorded_blocks


def render(op, records, *, counted=False):
    rows = [Row(0, "subsImm", (1, 0, 0, 1, 0), "next", (1,)), op,
            Row(0, "ret", (30,), "indirect", ())]
    plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"),
                           blocks=split_basic_blocks(rows), returns=(2,), calls=())
    return emit_recorded_blocks(plan, rows, 0, records, counted=counted)["CtExampleRecordedBlock0.lean"]


class RecordBlockTests(unittest.TestCase):
    def test_conditional(self):
        for tag, fields, fn in [("condBranch", (524287, 1), "bcond"),
                                ("cbz", (1, 524287, 0), "cbz")]:
            with self.subTest(tag=tag):
                text = render(Row(0, tag, fields, "branch", (0, 2)),
                              {"CtExampleRecord0.lean": "theorem seg0Body (a x : State) : ∃ y, True"})
                self.assertIn("placed : ∀ i < 2,", text)
                self.assertIn("positive : ∀ i < count,", text)
                self.assertIn("theorem block0_taken", text)
                self.assertIn("theorem block0_fall", text)
                self.assertEqual(text.count("Recorded." + fn), 2)
                self.assertEqual(text.count("log.append last"), 2)
                self.assertIn("det s₀ x base g sp fl V", text)

    def test_coverage_on_anchor(self):
        text = render(Row(0, "addImm", (1, 0, 0, 1, 0), "next", (2,)),
                      {"CtExampleRecord0.lean": "theorem seg0Body (a x : State)\n"
                       "    (span1 : SpanAt P sp 4 (align 1))\n"
                       "    (normal1 : WriteNormalOK E a sp 4)\n    : ∃ y, True"})
        self.assertIn("(cover : Coverage0 E P align s₀ base g sp fl V)", text)
        self.assertIn("positive P cover.span1 cover.normal1", text)
        self.assertNotIn("Recorded.bcond", text)

    def test_counted_branch(self):
        text = render(Row(0, "condBranch", (524287, 1), "branch", (0, 2)),
                      {"CtExampleRecord0.lean": "theorem seg0Body (a x : State) : ∃ y, True"},
                      counted=True)
        self.assertEqual(text.count("RecordedContractN plan E P 2 "), 2)
        self.assertEqual(text.count("exact ⟨t,run.append edge"), 2)

    def test_missing_body(self):
        with self.assertRaisesRegex(ValueError, "anchored segment"):
            render(Row(0, "addImm", (1, 0, 0, 1, 0), "next", (2,)),
                   {"CtExampleRecord0.lean": "theorem seg0 "})

    def test_jump(self):
        text = render(Row(0, "jump", (1,), "jump", (2,)),
                      {"CtExampleRecord0.lean": "theorem seg0Body (a x : State) : ∃ y, True"})
        self.assertIn("theorem block0 ", text)
        self.assertIn("Recorded.jump", text)
        self.assertIn("jump_taken_eq base entry 1 2 1#26", text)
        self.assertNotIn("hCond", text)
        self.assertNotIn("block0_fall", text)

    def test_isolated_cbz(self):
        rows = [Row(0, "cbz", (1, 0, 1), "branch", (0, 1)),
                Row(0, "ret", (30,), "indirect", ())]
        p = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"),
                            blocks=split_basic_blocks(rows), returns=(1,), calls=())
        text = emit_recorded_blocks(p, rows, 0, {})["CtExampleRecordedBlock0.lean"]
        self.assertEqual(text.count("Recorded.cbz"), 2)
        self.assertEqual(text.count("edge,exit,out,last⟩"), 4)
        self.assertNotIn("seg0Body", text)
        self.assertNotIn("Record0", text)
