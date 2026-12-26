# SPDX-License-Identifier: Apache-2.0
"""Indexed memory operands are evaluated before the destination changes."""
import unittest

from ..encodings import Row
from .transfer import Expr, memory, trace, writes


def ins(tag, *fields):
    return Row(0, tag, fields, "next", ())


class IndexedTransfer(unittest.TestCase):
    def test_unknown_index(self):
        row = ins("strbReg", 2, 3, 0, 1, 0)
        step, = trace([row])
        self.assertEqual(writes(row), set())
        self.assertEqual(step.before, step.after)
        self.assertTrue(step.access.write)
        self.assertIsNone(step.access.ea)
        self.assertEqual(step.access.size, 1)

    def test_sign_and_shift(self):
        index = ins("movn", 0, 0, 1, 2)
        for tag, fields, expected in (
            ("strbReg", (2, 6, 1, 31, 3), Expr(0, -2)),
            ("strReg", (1, 2, 6, 1, 1, 3), Expr(2, -16)),
            ("ldrbReg", (2, 2, 0, 1, 2), Expr(2, 2**32-2)),
            ("sturb", (511, 1, 0), Expr(2, -1)),
            ("sturh", (510, 1, 0), Expr(2, -2)),
            ("ldurb", (504, 1, 2), Expr(2, -8)),
            ("ldurh", (7, 1, 2), Expr(2, 7)),
        ):
            row = ins(tag, *fields)
            step = trace([index, row])[-1]
            self.assertEqual(step.access.ea, expected)
            self.assertEqual(writes(row), {2} if tag.startswith("ld") else set())
            self.assertEqual(step.access.size, 8 if tag == "strReg" else 2 if tag.endswith("h") else 1)
            self.assertEqual(step.access.write, tag.startswith("st"))

    def test_moved_base(self):
        """Pre-index: the access is at the new base. Post-index: at the old one. Both write the same new base."""
        for tag, fields, at, size in (
            ("ldrPre", (1, 8, 1, 2), 8, 8), ("ldrPre", (0, 508, 1, 2), -4, 4), ("ldrbPre", (1, 1, 2), 1, 1),
            ("ldrhPre", (510, 1, 2), -2, 2), ("strbPre", (511, 1, 2), -1, 1), ("strhPre", (2, 1, 31), 2, 2),
            ("strhPost", (4, 1, 31), 0, 2), ("ldpPre", (1, 2, 3, 1, 2), 16, 8), ("ldpPre", (1, 126, 3, 1, 2), -16, 8),
        ):
            with self.subTest(tag=tag, fields=fields):
                row = ins(tag, *fields)
                step, = trace([row])
                self.assertEqual((step.access.ea, step.access.write), (Expr(2, at), tag.startswith("st")))
                self.assertEqual(memory(row)[1], size)
                self.assertEqual(step.after.regs[1], Expr(2, 4 if tag == "strhPost" else at))
                self.assertEqual(writes(row), {1, 2, 3} if tag == "ldpPre" else {1, 2} if tag.startswith("ld") else {1})

    def test_moved_base_is_no_transfer_register(self):
        for row in (ins("ldrPre", 1, 8, 1, 1), ins("strhPost", 2, 1, 1), ins("ldpPre", 1, 2, 1, 1, 2)):
            with self.assertRaisesRegex(ValueError, "overlapping writeback"):
                memory(row)

    def test_zero_and_base_alias(self):
        step, = trace([ins("ldrbReg", 31, 3, 0, 4, 4)])
        self.assertEqual(step.access.ea, Expr(5))
        self.assertEqual(step.after.regs[4].source, "value")

    def test_scaled_memory_width(self):
        index = ins("movz", 1, 0, 3, 5)
        for tag, size, prefixes in (
            ("ldrhReg", 2, ((),)), ("strhReg", 2, ((),)),
            ("ldrswReg", 4, ((),)), ("ldrsbReg", 1, ((0,), (1,))),
            ("ldrshReg", 2, ((0,), (1,))),
        ):
            for fields in prefixes:
                row = ins(tag, *fields, 5, 3, 1, 31, 5)
                step = trace([index, row])[-1]
                self.assertEqual(step.access.size, size)
                self.assertEqual(step.access.ea, Expr(0, 3*size))
                self.assertEqual(step.access.write, tag == "strhReg")
                self.assertEqual(writes(row), set() if tag == "strhReg" else {5})
