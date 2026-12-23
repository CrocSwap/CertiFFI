# SPDX-License-Identifier: Apache-2.0
"""Reach a loop header using only registers preserved across the actual call."""
import unittest

from .emit_block import render_blocks, split_basic_blocks
from .render import EmitConfig, Span
from .safety.loop import infer_loops, LoopGap
from .safety.loop_tail import resume_registers, tail
from .safety.transfer import trace
from .test_safety_loop import ins, listing


class TestTail(unittest.TestCase):
    def check_shape(self, rows, saved, count, term):
        keeps = {j: saved for j, row in enumerate(rows) if row.flow == "call"}
        loop, = infer_loops(rows, preserves=keeps)
        steps = trace(rows, calls=keeps, loops=(loop,))
        k, = [b.idx for b in split_basic_blocks(rows) if b.end == loop.exit]
        states = {}
        span = Span("X", "x", len(rows)*4, len(rows), "XText", "x", "")
        render_blocks(EmitConfig("Test", "Test"), span, 0, rows, snapshot_steps=states)
        carries = resume_registers(steps, loop, saved)
        self.assertIn("prior.snap.2.1", carries)
        with self.assertRaisesRegex(LoopGap, "unpreserved"):
            resume_registers(steps, loop, saved - {loop.counter.reg})
        for take in (False, True):
            text = tail(rows, steps, states[k], loop, taken=take, count=count, header="Regs")
            self.assertEqual("nextRegs" in text, take)
            if take:
                self.assertIn(term, text)
        with self.assertRaises(ValueError):
            tail(rows, steps, states[k][1:], loop, taken=True, count=count, header="Regs")

    def test_up(self):
        rows = listing(ins("movz", 0, 0, 1, 27), ins("orr", 1, 0, 3, 0, 31, 26),
                       ins("orr", 1, 0, 26, 0, 31, 0), ins("bl", -8),
                       ins("addImm", 1, 27, 27, 1, 0), ins("addImm", 1, 26, 26, 16, 0),
                       ins("subsImm", 1, 31, 27, 5, 0), ins("condBranch", 2, 1), ins("ret", 30))
        self.check_shape(rows, {26, 27, 31}, "4", "Loop.nextAddress (stride := 16)")

    def test_down(self):
        rows = listing(ins("cbz", 0, 6, 4), ins("orr", 0, 0, 4, 0, 31, 23),
                       ins("orr", 1, 0, 23, 0, 31, 1), ins("bl", 8),
                       ins("subsImm", 0, 23, 23, 1, 0), ins("condBranch", 2, 1), ins("ret", 30))
        self.check_shape(rows, {23, 31}, "n", "have updated : t.g[23]")
