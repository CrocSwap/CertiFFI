# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from ..encodings import decode
from .layout import pages
from .transfer import Expr, trace


def pair(delta, offset, reg=5, extra=0):
    d = delta % (1 << 21)
    page = 0x90000000 | (d & 3) << 29 | (d >> 2) << 5 | reg
    add = (0x91000000 | offset << 10 | reg << 5 | reg) ^ extra
    return [decode("pair", 0, page), decode("pair", 1, add)]


class LayoutTests(unittest.TestCase):
    def test_backward_and_forward(self):
        for entry, delta in [(0x4ffc, -3), (0x1040, 5)]:
            rows = pair(delta, 4032)
            dest = (entry & ~4095) + delta*4096 + 4032
            got = pages(rows, entry, {32: dest})
            self.assertEqual(got, {0: Expr(32, -4032)})
            self.assertEqual(trace(rows, pages=got)[1].after.regs[5], Expr(32))
            self.assertFalse(pages(rows, entry, {32: dest+1}))

    def test_page_of_instruction(self):
        rows = [decode("before", 0, 0x91000400)] + pair(0, 0)
        self.assertEqual(pages(rows, 0xffc, {41: 0x1000}), {1: Expr(41)})

    def test_fixed_operands(self):
        for extra in (1, 32, 1 << 22, 1 << 31):
            self.assertFalse(pages(pair(0, 1, extra=extra), 0, {32: 1}))
        self.assertFalse(pages(pair(0, 1, reg=31), 0, {32: 1}))

    def test_bad_inputs(self):
        rows = pair(-1, 0)
        for va, roots in [(3, {}), ((1 << 55)-4, {}), (0, {3: 8}), (0, {32: 1, 33: 1})]:
            with self.assertRaises(ValueError):
                pages(rows, va, roots)
        rows[0] = replace(rows[0], fields=(0, 0, 5))
        with self.assertRaisesRegex(ValueError, "operand mismatch"):
            pages(rows, 0, {32: 0})


class FootprintTests(unittest.TestCase):
    def setUp(self):
        self.code = [dict(va=0x1000, words=[0x97fffc00, 0xd65f03c0]),
                     dict(va=0, words=[0xd65f03c0])]
        self.edge = {(0, 0): 1}

    def check(self):
        from .layout import footprint
        return footprint(self.code, {(0, 0)}, self.edge)

    def test_signed_call(self):
        self.assertEqual(self.check(), ([0, 1], {0: [(0, 1)]}))

    def test_wrong_destination(self):
        self.code[1]["va"] += 4
        with self.assertRaisesRegex(ValueError, "wrong call destination"):
            self.check()

    def test_missing_resume(self):
        self.code[0]["words"].pop()
        with self.assertRaisesRegex(ValueError, "missing call or resume"):
            self.check()

    def test_missing_binding(self):
        self.edge.clear()
        with self.assertRaisesRegex(ValueError, "unknown symbol"):
            self.check()

    def test_wrong_opcode(self):
        self.code[0]["words"][0] = 0x17fffc00
        with self.assertRaisesRegex(ValueError, "expected direct call"):
            self.check()
