# SPDX-License-Identifier: Apache-2.0
"""Synthetic loops exercise shape inference independently of any image."""
from dataclasses import replace
import unittest

from .encodings import Row
from .safety.loop import LoopGap, infer_loops
from .safety.transfer import Expr, trace


def ins(tag, *fields):
    return tag, fields


def listing(*items):
    rows = []
    for i, (tag, f) in enumerate(items):
        if tag in ("cbz", "cbnz", "condBranch"):
            dst = f[1] if tag != "condBranch" else f[0]
            flow, targets = "branch", (dst, i+1)
        elif tag == "bl":
            flow, targets = "call", (f[0], i+1)
        elif tag == "ret":
            flow, targets = "indirect", ()
        else:
            flow, targets = "next", (i+1,)
        rows.append(Row(0, tag, f, flow, targets))
    return rows


def count_up(step=3, stop=14):
    return listing(ins("movz", 0, 0, 2, 12), ins("orr", 1, 0, 11, 0, 31, 3),
                   ins("bl", -8), ins("addImm", 1, 12, 12, step, 0),
                   ins("addImm", 1, 11, 11, 24, 0), ins("subsImm", 1, 31, 12, stop, 0),
                   ins("condBranch", 1, 1), ins("ret", 30))


def countdown(step=8):
    return listing(ins("cbz", 1, 5, 6), ins("ldrPost", 1, step % 512, 5, 9),
                   ins("addShift", 1, 0, 9, 0, 4, 4), ins("subsImm", 1, 6, 6, 1, 0),
                   ins("condBranch", 1, 1), ins("ret", 30))


class TestAffineLoop(unittest.TestCase):
    def test_guarded_post_index(self):
        for k in (-256, -8, 0, 8, 255):
            loop, = infer_loops(countdown(k), preserves={})
            self.assertEqual((loop.guard, loop.head, loop.exit), (0, 1, 5))
            self.assertIsNone(loop.count)
            self.assertEqual((loop.counter.reg, loop.counter.step), (6, -1))
            self.assertEqual(loop.delta(5, 1), (0, k))
            self.assertEqual(loop.delta(5, 2), (k, k))
            self.assertEqual(loop.delta(8, 2), (0, 0))
            with self.assertRaisesRegex(LoopGap, "clobbered"):
                loop.delta(4, 2)

    def test_fixed_stride_across_child(self):
        loop, = infer_loops(count_up(), preserves={2: {11, 12, 31}})
        self.assertEqual((loop.count, loop.calls), (4, (2,)))
        self.assertEqual(loop.delta(11, 2), (0, 24))
        self.assertEqual(loop.delta(11, 5), (24, 24))
        self.assertEqual(loop.delta(31, 2), (0, 0))
        loop.check_cursor(11, 2, 0, 24)
        with self.assertRaisesRegex(LoopGap, "stale cursor"):
            loop.check_cursor(11, 2, 24, 24)
        with self.assertRaisesRegex(LoopGap, "outside"):
            loop.delta(11, loop.exit)

    def test_clobbered(self):
        with self.assertRaisesRegex(LoopGap, "missing child"):
            infer_loops(count_up(), preserves={})
        with self.assertRaisesRegex(LoopGap, "counter 12 clobbered"):
            infer_loops(count_up(), preserves={2: {11}})
        loop, = infer_loops(count_up(), preserves={2: {12}})
        with self.assertRaisesRegex(LoopGap, "clobbered register 11"):
            loop.delta(11, 2)

    def test_limit_and_guard(self):
        for stop in (1, 2, 12):
            with self.assertRaisesRegex(LoopGap, "cannot reach"):
                infer_loops(count_up(stop=stop), preserves={2: {11, 12}})
        rows = countdown()
        rows[0] = replace(rows[0], fields=(1, 5, 7))
        with self.assertRaisesRegex(LoopGap, "guard"):
            infer_loops(rows, preserves={})
        rows = countdown()
        rows[3] = replace(rows[3], fields=(0, 6, 6, 1, 0))
        with self.assertRaisesRegex(LoopGap, "guard"):
            infer_loops(rows, preserves={})

    def test_zero_count_and_truncation(self):
        rows = listing(ins("movz", 1, 0, 0, 6), ins("cbz", 1, 5, 6),
                       ins("addImm", 0, 2, 2, 4, 0), ins("subImm", 1, 6, 6, 1, 0),
                       ins("cbnz", 1, 2, 6), ins("ret", 30))
        loop, = infer_loops(rows, preserves={})
        self.assertEqual(loop.count, 0)
        with self.assertRaisesRegex(LoopGap, "truncated"):
            loop.delta(2, 2)

    def test_modified_body(self):
        rows = countdown()
        rows[2] = Row(0, "cbz", (1, 5, 8), "branch", (5, 3))
        with self.assertRaisesRegex(LoopGap, "early exit"):
            infer_loops(rows, preserves={})
        rows = countdown()
        rows[1] = replace(rows[1], fields=(1, 8, 5, 5))
        with self.assertRaisesRegex(LoopGap, "overlapping writeback"):
            infer_loops(rows, preserves={})
        rows = countdown()
        rows[3] = replace(rows[3], tag="subImm")
        with self.assertRaisesRegex(LoopGap, "missing loop flag"):
            infer_loops(rows, preserves={})

    def test_call_argument_and_current_access(self):
        rows = count_up()
        effects = {2: {11, 12, 31}}
        steps = trace(rows, calls=effects, loops=infer_loops(rows, preserves=effects))
        self.assertEqual(steps[2].before.regs[3], Expr(12, 0, 24))
        rows = countdown(-16)
        steps = trace(rows, loops=infer_loops(rows, preserves={}))
        self.assertEqual(steps[1].access.ea, Expr(6, 0, -16))
        self.assertEqual(steps[1].after.regs[5], Expr(6, -16, -16))

    def test_update_after_compare(self):
        rows = count_up()
        rows[3] = replace(rows[3], tag="subsImm", fields=(1, 31, 12, 14, 0))
        rows[5] = replace(rows[5], tag="addImm", fields=(1, 12, 12, 3, 0))
        with self.assertRaisesRegex(LoopGap, "update order"):
            infer_loops(rows, preserves={2: {11, 12}})

    def test_shifted_immediate_and_preindex(self):
        rows = countdown()
        rows[1] = replace(rows[1], tag="ldpPre", fields=(1, 126, 7, 5, 9))
        rows[2] = replace(rows[2], tag="addImm", fields=(1, 10, 10, 2, 1))
        loop, = infer_loops(rows, preserves={})
        self.assertEqual(loop.delta(10, 2), (0, 8192))
        self.assertEqual(loop.delta(5, 1), (0, -16))
        steps = trace(rows, loops=(loop,))
        self.assertEqual(steps[1].access.ea, Expr(6, -16, -16))

    def test_clear_cursor_and_counter_on_dynamic_exit(self):
        rows = countdown()
        loop, = infer_loops(rows, preserves={})
        steps = trace(rows, loops=(loop,))
        self.assertIsNone(steps[loop.exit].before.regs[5])
        self.assertIsNone(steps[loop.exit].before.regs[6])
        self.assertIsNone(steps[loop.head].before.regs[4])

    def test_last_use_is_before_end(self):
        rows = count_up()
        effects = {2: {11, 12, 31}}
        loop, = infer_loops(rows, preserves=effects)
        steps = trace(rows, calls=effects, loops=(loop,))
        used = steps[2].before.regs[3]
        end = steps[loop.exit].before.regs[11]
        self.assertEqual(used.off + used.stride * loop.count, end.off)
        self.assertLess(used.off + used.stride * (loop.count-1), end.off)
        self.assertEqual(end.stride, 0)

    def test_guard_copy_countdown(self):
        for sf in (0, 1):
            rows = listing(ins("cbz", sf, 6, 3), ins("orr", sf, 0, 3, 0, 31, 9),
                           ins("addImm", 1, 0, 31, 0, 0), ins("bl", 6),
                           ins("subsImm", sf, 9, 9, 1, 0),
                           ins("condBranch", 2, 1), ins("ret", 30))
            effects = {3: {9, 31}}
            loop, = infer_loops(rows, preserves=effects)
            self.assertEqual((loop.guard, loop.guard_source, loop.counter.reg), (0, 3, 9))
            self.assertIsNone(loop.count)
            steps = trace(rows, calls=effects, loops=(loop,))
            self.assertEqual(steps[3].before.regs[9], Expr(4, 0, -1, width=32 << sf))
            self.assertIsNone(steps[6].before.regs[9])
            original = rows[1]
            for j, x in enumerate((1-sf, 1, 8, 1, 7, 10)):
                f = list(original.fields)
                f[j] = x
                rows[1] = replace(original, fields=tuple(f))
                with self.assertRaisesRegex(LoopGap, "exact copy"):
                    infer_loops(rows, preserves=effects)
