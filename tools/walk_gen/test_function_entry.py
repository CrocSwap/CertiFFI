# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .encodings import Row
from .function_entry import emit_call, emit_entry, layout
from .function_spec import Buffer, FunctionSpec, Scalar


class EntryTests(unittest.TestCase):
    def setUp(self):
        self.dst = Buffer("dst", 0, 32, "rw", 8)
        self.src = Buffer("src", 1, 32, "r", 8)
        self.child = FunctionSpec("child", (self.dst,), 0, ("dst",))
        self.parent = FunctionSpec("parent", (self.dst, self.src), 48, ("dst",))
        self.rows = [Row(0, "subImm", (1, 31, 31, 48, 0), "next", (1,)),
                     Row(0, "addImm", (1, 0, 31, 0, 0), "next", (2,)),
                     Row(0, "bl", (3,), "call", (5, 3)),
                     Row(0, "ret", (), "indirect", ())]

    def test_private_placement(self):
        sp, p = layout(self.parent, 128)
        self.assertLessEqual(128, sp)
        self.assertLessEqual(sp, min(p.values()))
        self.assertEqual(max(p.values()) + 32, 4096)
        with self.assertRaises(ValueError):
            layout(self.parent, 4096)

    def test_exact_and_inactive(self):
        spec = replace(self.parent, exact=(("dst", "src"),))
        _, p = layout(spec, 64)
        self.assertEqual(p[0], p[1])
        spec = replace(spec, buffers=(self.dst, replace(self.src, size=0)))
        self.assertNotIn(1, layout(spec, 64)[1])

    def test_public_count(self):
        code = emit_entry(replace(self.parent, scalars=(Scalar("count", 2, 32),)), 64)
        self.assertIn("gpr[2].extractLsb' 0 32", code)
        self.assertNotIn("x2 ≠ 0", code)

    def test_arguments_and_link(self):
        code = emit_call(self.parent, self.child, self.rows, 2, 80)
        self.assertIn("snap.g[0] = a.stack + 80#64", code)
        self.assertIn("pc + 4#64", code)
        self.assertIn("BlPost u v 3#26", code)
        self.assertIn("a.stack,pc + 4#64,a.stack + 80#64", code)

    def test_reject_bad_offset_alignment_or_depth(self):
        for off in (1, 5, 24, 48):
            rows = list(self.rows)
            rows[1] = replace(rows[1], fields=(1, 0, 31, off, 0))
            with self.subTest(off=off), self.assertRaises(ValueError):
                emit_call(self.parent, self.child, rows, 2, 80)
        with self.assertRaises(ValueError):
            emit_call(self.parent, self.child, self.rows, 2, 80, caller_depth=112)

    def test_reject_read_only_forward(self):
        rows = list(self.rows)
        rows[1] = replace(rows[1], fields=(1, 0, 1, 0, 0))
        with self.assertRaises(ValueError):
            emit_call(self.parent, self.child, rows, 2, 80)

    def test_reject_missing_alias(self):
        alias = replace(self.child, buffers=(self.dst, self.src))
        rows = list(self.rows)
        rows[1] = replace(rows[1], fields=(1, 1, 0, 0, 0))
        with self.assertRaises(ValueError):
            emit_call(self.parent, alias, rows, 2, 80)
