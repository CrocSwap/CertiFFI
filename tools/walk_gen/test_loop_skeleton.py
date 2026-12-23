# SPDX-License-Identifier: Apache-2.0
"""Control and recurrence mutations independent of the supplied value model."""
import unittest

from .safety.loop_skeleton import Unsupported, discover
from .test_array_shape import fold, listing


def compare(a, b):
    return ("subsShift", 1, 0, b, 0, a, 31)


def end_loop():
    return [compare(6, 7), ("condBranch", 5, 0),
            ("ldrPost", 1, 8, 6, 8), ("eorShift", 1, 0, 8, 0, 0, 0),
            compare(7, 6), ("condBranch", -3, 1), ("ret", 30)]


def index_loop():
    return [("cbz", 1, 7, 4), ("movz", 1, 0, 0, 5),
            ("ldrReg", 1, 5, 3, 1, 2, 3), ("strbPost", 1, 0, 3),
            ("addImm", 1, 5, 5, 1, 0), compare(4, 5),
            ("condBranch", -4, 1), ("ret", 30)]


def rotated():
    # The first trip jumps over the common increment. Both body paths
    # return to that increment, and one skips the second load.
    return [("cbz", 1, 9, 4), ("jump", 4),
            ("subsImm", 1, 4, 4, 1, 0), ("addImm", 1, 2, 2, 16, 0),
            ("condBranch", 5, 0), ("ldrU", 1, 0, 2, 9),
            ("cbz", 1, -4, 9), ("ldrU", 1, 1, 2, 8),
            ("jump", -6), ("ret", 30)]


class SkeletonTest(unittest.TestCase):
    def test_same_control_different_values(self):
        a = fold()
        b = a.copy()
        b[4] = ("eorShift", 1, 0, 8, 0, 7, 7)
        self.assertEqual(discover(listing(*a)), discover(listing(*b)))

    def test_pointer_end(self):
        shape = discover(listing(*end_loop()))
        self.assertEqual((shape.kind, shape.counter, shape.bound, shape.step),
                         ("pointer-end", 6, 7, 8))
        self.assertEqual(shape.cursors[0].stride, 8)
        self.assertEqual((shape.guard, shape.bypass, shape.exit), (1, 6, 6))

    def test_count_up_store(self):
        shape = discover(listing(*index_loop()))
        self.assertEqual((shape.kind, shape.counter, shape.bound), ("count-up", 5, 4))
        self.assertEqual([(c.stride, c.write) for c in shape.cursors], [(8, False), (1, True)])

    def test_rotated_paths(self):
        shape = discover(listing(*rotated()))
        self.assertTrue(shape.rotated)
        self.assertEqual((shape.head, shape.test, shape.exit), (5, 4, 9))
        self.assertEqual(len(shape.paths), 2)
        self.assertEqual([c.stride for c in shape.cursors], [16, 16])

    def test_one_early_exit(self):
        ops = fold()
        ops[4] = ("cbnz", 1, 3, 8)
        shape = discover(listing(*ops))
        self.assertEqual(shape.early, ((4, 7),))
        self.assertIn("upper bound", shape.obligations[-1])

    def test_guard_at_head(self):
        shape = discover(listing(("cbz", 1, 4, 3), ("ldrbPost", 1, 1, 5),
                                 ("subImm", 1, 3, 3, 1, 0), ("cbz", 0, -3, 5),
                                 ("ret", 30)))
        self.assertEqual((shape.head, shape.test, shape.early), (0, 0, ((3, 4),)))

    def test_rejections(self):
        for make, word, bad in (
            (fold, 2, ("cbnz", 1, 5, 5)),                  # inverted bypass
            (fold, 2, ("cbz", 1, 5, 6)),                   # different counter
            (fold, 2, ("cbz", 0, 5, 5)),                   # narrowed guard
            (fold, 3, ("ldrPost", 1, 0, 9, 8)),            # stationary cursor
            (fold, 4, ("orr", 1, 0, 8, 0, 31, 9)),         # lost next pointer
            (fold, 5, ("subsImm", 1, 5, 5, 2, 0)),         # skips zero
            (fold, 5, ("subImm", 1, 5, 5, 1, 0)),          # lost flags
            (fold, 6, ("condBranch", -3, 0)),              # inverted latch
            (fold, 6, ("condBranch", 4, 1)),               # outside listing
            (end_loop, 3, ("addImm", 1, 7, 7, 1, 0)),      # moving limit
            (end_loop, 4, compare(6, 8)),                  # load as limit
            (index_loop, 1, ("movz", 1, 0, 1, 5)),         # stale count-up origin
            (rotated, 7, ("addImm", 1, 2, 2, 8, 0)),       # inconsistent stride
        ):
            with self.subTest(word=word, mutation=bad):
                ops = make()
                ops[word] = bad
                with self.assertRaises(ValueError):
                    discover(listing(*ops))

    def test_incomplete_decode(self):
        rows = listing(*fold())
        rows[4] = None
        with self.assertRaisesRegex(Unsupported, "missing decode"):
            discover(rows)

    def test_exit_before_load_does_not_count_an_element(self):
        ops = [("cbz", 1, 7, 4), ("movz", 1, 0, 1, 5), compare(5, 4),
               ("condBranch", 4, 2), ("ldrPost", 1, 8, 2, 3),
               ("addImm", 1, 5, 5, 1, 0), ("jump", -4), ("ret", 30)]
        with self.assertRaisesRegex(Unsupported, "before the body|precedes"):
            discover(listing(*ops))

    def test_conditional_unit_cannot_initialize_counter(self):
        ops = [("cbz", 1, 9, 4), ("movz", 1, 0, 0, 5),
               ("subsImm", 1, 31, 5, 0, 0), ("csinc", 1, 31, 0, 31, 6),
               ("addShift", 1, 0, 6, 0, 5, 5), ("ldrPost", 1, 8, 2, 8),
               compare(5, 4), ("addImm", 1, 5, 5, 1, 0),
               ("condBranch", -3, 3), ("ret", 30)]
        with self.assertRaisesRegex(Unsupported, "conditional setup"):
            discover(listing(*ops))
