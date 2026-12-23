# SPDX-License-Identifier: Apache-2.0
"""Indexed memory operands are evaluated before the destination changes."""
import unittest

from ..encodings import Row
from .transfer import Expr, trace, writes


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
        ):
            row = ins(tag, *fields)
            step = trace([index, row])[-1]
            self.assertEqual(step.access.ea, expected)
            self.assertEqual(writes(row), {2} if tag == "ldrbReg" else set())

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
