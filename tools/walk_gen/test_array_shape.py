# SPDX-License-Identifier: Apache-2.0
"""Build synthetic listings from fields, without using program names or artifacts."""
import unittest
from dataclasses import replace

from .encodings import decode
from .kernel_encodings import ALL_ENCODINGS
from .safety.array_shape import Gap, LoopShape, recognize


def listing(*ops):
    forms = {name: (base, layout) for name, base, _, layout in ALL_ENCODINGS}
    result = []
    for i, (tag, *fields) in enumerate(ops):
        base, layout = forms[tag]
        assert len(layout) == len(fields)
        word = base
        for x, (pos, bits) in zip(fields, layout):
            word |= (x % (1 << bits)) << pos
        result.append(decode("test", i, word, ALL_ENCODINGS))
    return result


def fold(base=6, cursor=9, count=5, value=8, acc=7):
    return [
        ("orr", 1, 0, base, 0, 31, cursor),
        ("movz", 1, 0, 0, acc),
        ("cbz", 1, 5, count),
        ("ldrPost", 1, 8, cursor, value),
        ("addShift", 1, 0, value, 0, acc, acc),
        ("subsImm", 1, count, count, 1, 0),
        ("condBranch", -3, 1),
        ("ret", 30),
    ]


class Recognition(unittest.TestCase):
    def test_accumulator_copy_width(self):
        for sf, tag, expected in ((0, "movz", 0), (1, "movz", 1 << 32),
                                  (0, "movn", (1 << 32) - 1),
                                  (1, "movn", (1 << 64) - 1 - (1 << 32))):
            ops = fold()
            ops[1:2] = [(tag, 1, 2, 1, 12), ("orr", sf, 0, 12, 0, 31, 7)]
            s, = recognize(listing(*ops))
            self.assertIsInstance(s, LoopShape)
            self.assertEqual(s.zero, expected)

    def test_permutations(self):
        for regs in ((6, 9, 5, 8, 7), (2, 4, 3, 5, 2), (1, 3, 0, 2, 1)):
            s, = recognize(listing(*fold(*regs)))
            self.assertIsInstance(s, LoopShape)
            self.assertEqual((s.base, s.cursor, s.counter, s.element, s.accumulator), regs)
            self.assertEqual((s.guard, s.head, s.latch, s.exit), (2, 3, 6, 7))
            self.assertEqual((s.init, s.load, s.update, s.decrement), (1, 3, 4, 5))
            self.assertEqual((s.zero_target, s.enter_cost, s.body_cost), (7, 3, 4))
            self.assertEqual((s.counter_step, s.bound, s.stride), (-1, 0, 8))

    def test_separate_increment_and_different_cost(self):
        ops = fold()[1:]
        ops[1] = ("cbz", 1, 6, 5)
        ops[2:4] = [("ldrU", 1, 0, 9, 8), ("addImm", 1, 9, 9, 8, 0),
                    ("eorShift", 1, 0, 7, 0, 8, 7)]
        ops[-2] = ("condBranch", -4, 1)
        s, = recognize(listing(*ops))
        self.assertIsInstance(s, LoopShape)
        self.assertIsNone(s.cursor_init)
        self.assertEqual((s.base, s.op, s.enter_cost, s.body_cost), (9, "eorShift", 2, 5))

    def test_mutations(self):
        for i, bad in (
            (0, ("orr", 1, 0, 5, 0, 31, 9)),
            (1, ("movz", 1, 0, 0, 9)),
            (2, ("cbz", 1, 4, 5)), (2, ("cbz", 1, 5, 8)),
            (3, ("ldrPost", 1, 4, 9, 8)), (3, ("ldrPost", 1, 8, 9, 9)),
            (3, ("strPost", 1, 8, 9, 8)),
            (4, ("addShift", 1, 0, 8, 0, 6, 7)),
            (4, ("addShift", 1, 0, 8, 1, 7, 7)),
            (5, ("subsImm", 1, 5, 5, 2, 0)),
            (5, ("subImm", 1, 5, 5, 1, 0)),
            (6, ("condBranch", -3, 0)), (6, ("condBranch", -2, 1)),
            (7, ("ret", 9)),
        ):
            with self.subTest(word=i, bad=bad):
                ops = fold()
                ops[i] = bad
                gap, = recognize(listing(*ops))
                self.assertIsInstance(gap, Gap)
                self.assertTrue(gap.reason)

    def test_stale_row(self):
        rows = listing(*fold())
        rows[4] = replace(rows[4], word=rows[4].word ^ 1)
        gap, = recognize(rows)
        self.assertEqual(gap.word, 4)

    def test_no_loop_and_multiple_loops(self):
        self.assertIsInstance(recognize(())[0], Gap)
        gaps = recognize(listing(*fold(), *fold()))
        self.assertEqual([g.word for g in gaps], [6, 14])

    def test_store_gap_keeps_writeback(self):
        ops = fold()
        ops[3] = ("strPost", 1, 8, 9, 8)
        gap, = recognize(listing(*ops))
        self.assertIsInstance(gap, Gap)
        self.assertEqual((gap.head, gap.latch), (3, 6))
        self.assertEqual(gap.accesses, ((3, 9, 8, 8, True),))

    def test_compare_guard_is_not_a_length(self):
        ops = fold()
        ops[1:3] = [("subsShift", 1, 0, 4, 0, 9, 31), ("condBranch", 5, 0)]
        gap, = recognize(listing(*ops))
        self.assertEqual(gap.word, 2)
        self.assertIn("register equality", gap.reason)
        self.assertEqual(gap.accesses, ((3, 9, 8, 8, False),))

    def test_reserved_halfword(self):
        ops = fold()
        ops[1] = ("movz", 0, 2, 0, 7)
        gap, = recognize(listing(*ops))
        self.assertIsInstance(gap, Gap)
        self.assertEqual(gap.word, 1)
