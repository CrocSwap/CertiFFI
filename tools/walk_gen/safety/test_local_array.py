# SPDX-License-Identifier: Apache-2.0
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS
from .frame import infer
from .local_array import Array, analyze
from .loop_skeleton import Unsupported

ALLOC = ("subImm", 1, 31, 31, 16, 0)
POP = ("addImm", 1, 31, 31, 16, 0)
PAIR = ("stp", 1, 0, 1, 31, 0)
FIRST = ("strU", 1, 0, 31, 0)
SECOND = ("strU", 1, 1, 31, 1)
READ = ("ldrU", 1, 1, 31, 0)
RET = ("ret", 30)


def plan(*body, array=Array(16, 2)):
    rows = listing(ALLOC, *body, POP, RET, encodings=ENCODINGS)
    return analyze(rows, infer(rows), array)


class LocalArrayTests(unittest.TestCase):
    def test_pair(self):
        p = plan(PAIR, READ)
        self.assertEqual(p.prefix(1), 0)
        self.assertEqual(p.prefix(2), 2)
        self.assertEqual(p.sites[2].first, 1)
        self.assertFalse(p.before[4])

    def test_hole(self):
        p = plan(SECOND, READ, FIRST, READ)
        self.assertEqual(p.prefix(2), 0)
        self.assertEqual(p.prefix(4), 2)

    def test_join(self):
        p = plan(("cbz", 1, 3, 2), PAIR, ("jump", 2), SECOND, READ)
        self.assertEqual(p.before[5], {1})
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(("cbz", 1, 2, 2), PAIR, READ)

    def test_pop_push(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, POP, ALLOC, READ)

    def test_partial(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, ("strU", 0, 2, 31, 2), READ)
        self.assertEqual(plan(PAIR, ("strU", 0, 0, 31, 2), READ).before[3], {1})

    def test_loop_kill(self):
        with self.assertRaisesRegex(Unsupported, "uninitialized"):
            plan(PAIR, READ, ("strU", 0, 2, 31, 2), ("cbnz", 1, -2, 3))

    def test_bounds(self):
        with self.assertRaisesRegex(Unsupported, "boundary"):
            plan(PAIR, array=Array(8, 1))
        with self.assertRaisesRegex(Unsupported, "outside"):
            plan(READ, array=Array(24, 2))
        for args in [(16, 0), (12, 1), (8, 2)]:
            with self.assertRaises(Unsupported):
                Array(*args)
