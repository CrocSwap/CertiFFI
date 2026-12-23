# SPDX-License-Identifier: Apache-2.0
"""Bind local ADD and guard inputs to the loop recurrence."""
from dataclasses import replace
import unittest

from .safety.equations import projections
from .safety.loop import infer_loops, LoopGap
from .safety.loop_progress import advance, guard_count, increase, stack_arg
from .safety.transfer import trace
from .test_safety_loop import count_up, ins, listing
from .test_safety_loop_branch import fixture


class TestProgress(unittest.TestCase):
    def test_local_add(self):
        rows = count_up()
        loop, snap = fixture(rows)
        steps = trace(rows, calls={2: {11, 12, 31}}, loops=(loop,))
        eq = projections(rows, steps, snap)
        self.assertIn("Loop.increase 2 3 4", increase(loop, eq, "counter"))
        self.assertIn("g[11] + 24#64", advance(loop, eq, 11, "cursor"))
        with self.assertRaisesRegex(LoopGap, "positive cursor"):
            advance(loop, eq, 31, "bound")
        with self.assertRaisesRegex(LoopGap, "bounded"):
            increase(replace(loop, count=3), eq, "bad")
        with self.assertRaisesRegex(LoopGap, "local immediate"):
            stack_arg(eq, loop.latch, 12, "bad")

    def test_stack_rebase(self):
        rows = count_up()
        rows[4] = replace(rows[4], fields=(1, 11, 31, 40, 0))
        loop, snap = fixture(rows)
        steps = trace(rows, calls={2: {11, 12, 31}}, loops=(loop,))
        eq = projections(rows, steps, snap)
        self.assertIn("Loop.offset 40 (stack)", stack_arg(eq, loop.latch, 11, "stack"))
        rows[3] = replace(rows[3], fields=(1, 31, 31, 16, 0))
        with self.assertRaisesRegex(LoopGap, "local immediate"):
            stack_arg(eq, loop.latch, 11, "stack")

    def test_count_binding(self):
        for sf in (0, 1):
            rows = listing(ins("cbz", sf, 5, 7), ins("orr", sf, 0, 7, 0, 31, 11),
                           ins("bl", 12), ins("subsImm", sf, 11, 11, 1, 0),
                           ins("condBranch", 2, 1), ins("ret", 30))
            loop, = infer_loops(rows, preserves={2: {11}})
            row = dict(word=2, count=None, countWord=0, countReg=7, countWidth=32 << sf)
            expected = "(t).g[7]" if sf else "(BitVec.setWidth 32 (t).g[7])"
            self.assertEqual(guard_count(row, loop, "t"), expected+".toNat")
            for k in row:
                with self.assertRaisesRegex(LoopGap, "stale symbolic"):
                    guard_count(dict(row, **{k: 11}), loop, "t")
