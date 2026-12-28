# SPDX-License-Identifier: Apache-2.0
"""Synthetic loops only. Decoded program rows belong to generation."""
import unittest
from dataclasses import replace

from .emit_block import split_basic_blocks
from .encodings import Row
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Loop, LoopScope, Scalar
from .loop_access import emit_count_access
from .loop_bindings import emit_counted
from .loop_bytes import emit_byte_bodies, post_pair


def step(tag, fields, pc):
    return Row(0, tag, fields, "next", (pc + 1,))


class ByteLoops(unittest.TestCase):
    def setUp(self):
        self.rows = [
            step("subsImm", (0,31,4,8,0), 0),
            Row(0, "cbz", (0,0,4), "branch", (6,2)),
            step("subsImm", (0,1,1,1,0), 2),
            step("ldrbPost", (1,2,3), 3),
            step("strbPost", (1,5,3), 4),
            Row(0, "condBranch", (0,1), "branch", (2,6)),
            Row(0, "ret", (30,), "indirect", ())]
        self.loop = Loop(2, "n % 8", "I", scope=LoopScope())
        self.buf = Buffer("msg", 0, "n", "r", 1, capacity=16)
        spec = FunctionSpec("ct_test", (self.buf,), 16, (),
                            scalars=(Scalar("n",4,32),), loops=(self.loop,))
        self.plan = Schedule(spec, 16, (), tuple(split_basic_blocks(self.rows)), (6,))

    def plan_for(self, count, **changes):
        return replace(self.plan, spec=replace(self.plan.spec,
                       loops=(replace(self.loop, count=count),), **changes))

    def test_body(self):
        text, indices = emit_byte_bodies(self.plan, self.rows)
        self.assertEqual(indices, (1,))
        self.assertIn("CtTestRecords.seg1", text)
        self.assertIn("s.regs.gpr[2] 1 d", text)
        self.assertIn("WriteNormalOK env s s.regs.gpr[5] 1", text)
        self.assertIn("t.regs.gpr[5] = g[5] + 1#64", text)
        self.assertIn("IsaWitness.Release.Export.Walk.Counter.countdown", text)
        xor = step("eorShift", (0,0,6,0,3,3), 4)
        rows = self.rows[2:4] + [xor, self.rows[4]]
        self.assertEqual(post_pair(rows, 0, 4), (2,5))
        rows[2] = replace(xor, fields=(0,0,6,0,4,3))
        with self.assertRaisesRegex(ValueError, "XOR"):
            post_pair(rows, 0, 4)

    def test_bad_transfers(self):
        for pc, fields in [(2,(0,1,1,2,0)), (3,(1,1,3)), (3,(1,31,3)),
                           (4,(1,2,3)), (4,(1,5,4)), (4,(2,5,3)), (5,(0,0))]:
            with self.subTest(pc=pc, fields=fields), self.assertRaises(ValueError):
                rows = list(self.rows)
                rows[pc] = replace(rows[pc], fields=fields)
                emit_byte_bodies(self.plan, rows)

    def test_zero_and_tail(self):
        text = emit_count_access(self.plan, self.rows)
        self.assertIn("z.x4.toNat % 8", text)
        self.assertIn("8 * (z.x4.toNat / 8) +", text)
        self.assertIn("h.span0 pos", text)
        plan = self.plan_for("n / 8")
        rows = [self.rows[0], Row(0, "condBranch", (0,3), "branch", (6,2)),
                step("subImm", (0,1,1,8,0), 2),
                step("addImm", (1,5,5,8,0), 3),
                step("subsImm", (0,31,1,7,0), 4),
                Row(0, "condBranch", (0,8), "branch", (2,6)), self.rows[6]]
        plan = replace(plan, blocks=tuple(split_basic_blocks(rows)))
        full = emit_count_access(plan, rows)
        self.assertIn("Counter.compare32", full)
        self.assertIn("z.x4.toNat / 8 = 0", full)
        with self.assertRaisesRegex(ValueError, "width"):
            emit_count_access(self.plan_for("n / 4"), rows)

        self.assertIn("blockProgress2", full)
        self.assertIn("8 * k + z.x4.toNat % 8", full)
        rows[4] = replace(rows[4], fields=(0,31,1,8,0))
        with self.assertRaisesRegex(ValueError, "cursors"):
            emit_count_access(plan, rows)

    def test_optional(self):
        buf = replace(self.buf, size=8, capacity=None, active="n ≠ 0")
        plan = self.plan_for(8, buffers=(buf,))
        text = emit_count_access(plan, self.rows, optional={2:"msg"})
        for field in ("reg0","span0","apart0"):
            self.assertIn(f"h.{field} present", text)
        self.assertIn("enter ((skip2 z t live).mpr zero)", text)
        with self.assertRaisesRegex(ValueError, "optional"):
            emit_count_access(plan, self.rows, optional={3:"msg"})

    def test_bad_counts(self):
        for count in ("n / 0", "n - 1", "other % 8", "n", -1):
            with self.subTest(count=count), self.assertRaises(ValueError):
                emit_count_access(self.plan_for(count), self.rows)

    def test_unguarded(self):
        rows = list(self.rows)
        rows[1] = step("next", (), 1)
        text = emit_counted(rows, replace(self.loop, count=8))
        self.assertIn("(pos : 0 <", text)
        self.assertNotIn("skip", text)
        with self.assertRaisesRegex(ValueError, "positive"):
            emit_counted(rows, replace(self.loop, count=0))
        with self.assertRaisesRegex(ValueError, "guard"):
            emit_count_access(self.plan, rows)
