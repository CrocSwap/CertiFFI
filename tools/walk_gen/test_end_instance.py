# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace

from .safety.array_machine import emit_entry, emit_iteration
from .safety.end_fold import bind
from .safety.end_instance import emit
from .test_array_shape import listing
from .test_loop_skeleton import compare


def pointer_fold(src=5, cursor=6, limit=7, elem=9, acc=8):
    return [("orr", 1, 0, src, 0, 31, cursor), ("movz", 1, 0, 0, acc),
            compare(cursor, limit), ("condBranch", 5, 0),
            ("ldrPost", 1, 8, cursor, elem), ("eorShift", 1, 0, elem, 0, acc, acc),
            compare(limit, cursor), ("condBranch", -3, 1), ("ret", 30)]


class EndFoldTests(unittest.TestCase):
    def test_permutations(self):
        for roles in ((5, 6, 7, 9, 8), (3, 1, 2, 0, 3)):
            src, cursor, limit, elem, acc = roles
            rows = listing(*pointer_fold(*roles))
            text = emit(rows)
            self.assertIn(f"Loop.cmpZero g2 {limit} {cursor}", text)
            self.assertIn(f"Loop.cmpZero g2 {cursor} {limit}", text)
            self.assertIn(f"Scalar.xorX g1 {elem} {acc} {acc}", text)
            self.assertIn(f"addr s.regs.gpr[{src}]", text)
            self.assertIn("Loop.array", text)
            self.assertIn("Return.terminal", text)

    def test_operand_changes(self):
        for i, op in ((3, ("condBranch", 5, 1)), (4, ("ldrPost", 1, 4, 6, 9)),
                      (5, ("addShift", 1, 0, 9, 0, 8, 8)),
                      (5, ("eorShift", 1, 0, 9, 0, 8, 9)),
                      (6, compare(6, 7)), (7, ("condBranch", -2, 1)), (8, ("ret", 5))):
            ops = pointer_fold()
            ops[i] = op
            with self.subTest(op=op), self.assertRaises(ValueError):
                emit(listing(*ops))

    def test_stale_binding(self):
        rows = listing(*pointer_fold())
        s = bind(rows)
        for fn in (emit_entry, emit_iteration):
            with self.assertRaisesRegex(ValueError, "stale"):
                fn(rows, replace(s, cursor=4), preserve_from=10)
            with self.assertRaisesRegex(ValueError, "frame"):
                fn(rows, s, preserve_from=9)

    def test_stale_encoded_word(self):
        rows = listing(*pointer_fold())
        rows[5] = replace(rows[5], word=rows[5].word ^ 1)
        with self.assertRaisesRegex(ValueError, "stale decoded row"):
            emit(rows)
