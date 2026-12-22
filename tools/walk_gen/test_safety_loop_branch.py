# SPDX-License-Identifier: Apache-2.0
"""Branch fragments must test the correct width and the pre-write snapshot."""
from dataclasses import replace
import unittest

from .emit_block import render_blocks, split_basic_blocks
from .render import EmitConfig, Span
from .safety.loop import LoopGap, infer_loops
from .safety.loop_branch import emit_guard, emit_latch
from .test_safety_loop import count_up, ins, listing


def fixture(rows):
    calls = {i: {11, 12, 31} for i, row in enumerate(rows) if row.flow == "call"}
    loop, = infer_loops(rows, preserves=calls)
    blocks = split_basic_blocks(rows)
    k, = [b.idx for b in blocks if b.end == loop.exit]
    steps = {}
    span = Span("Example", "example", len(rows)*4, len(rows), "ExampleText", "example", "")
    render_blocks(EmitConfig("Test", "Test"), span, 0, rows, snapshot_steps=steps)
    return loop, steps[k]


class TestBranch(unittest.TestCase):
    def test_countup(self):
        rows = count_up()
        loop, steps = fixture(rows)
        for taken in (False, True):
            text = emit_latch(rows, loop, steps, taken=taken, count="4", counter="eq")
            self.assertIn("Loop.compare64", text)
            self.assertIn("(pcAt base 5) (b2_g_5 base g sp fl V)", text)
            self.assertIn(f"⟨1, 1⟩ {str(taken).lower()} rfl", text)
            self.assertIn("Loop.latch", text)

    def test_countdown(self):
        for sf in (0, 1):
            rows = listing(ins("cbz", sf, 5, 2), ins("orr", sf, 0, 2, 0, 31, 12),
                           ins("bl", 6), ins("subsImm", sf, 12, 12, 1, 0),
                           ins("condBranch", 2, 1), ins("ret", 30))
            loop, steps = fixture(rows)
            for taken in (False, True):
                code = emit_guard(rows, loop, taken=taken, count="n", counter="start",
                                  bound="bypass" if taken else "entered")
                self.assertIn(f"Loop.zero{32 << sf} (n := (n)) t.g 2", code)
                self.assertIn("Loop.guardStep", code)
                text = emit_latch(rows, loop, steps, taken=taken, count="n", counter="ct")
                self.assertIn(f"Loop.countdown{32 << sf}", text)
                self.assertIn("(pcAt base 3) g sp", text)
            with self.assertRaisesRegex(LoopGap, "stale guard"):
                emit_guard(rows, replace(loop, guard_source=8), taken=True, count="n",
                           counter="eq", bound="skip")

    def test_gaps(self):
        rows = count_up()
        loop, steps = fixture(rows)
        with self.assertRaisesRegex(LoopGap, "guard"):
            emit_guard(rows, loop, taken=False, count="4", counter="ct", bound="pos")
        with self.assertRaisesRegex(LoopGap, "snapshot"):
            emit_latch(rows, loop, steps[:-1], taken=True, count="4", counter="ct")
        with self.assertRaisesRegex(ValueError, "missing Lean"):
            emit_latch(rows, loop, steps, taken=True, count="4", counter="")
        rows[loop.latch] = replace(rows[loop.latch], targets=(loop.head+1, loop.exit))
        with self.assertRaisesRegex(LoopGap, "stale branch"):
            emit_latch(rows, loop, steps, taken=False, count="4", counter="ct")
