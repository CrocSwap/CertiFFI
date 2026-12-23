# SPDX-License-Identifier: Apache-2.0
"""Executed alignment and in-loop HINT #0 have different visit counts."""
import unittest

from ..test_typed_spec import listing
from .array_fold import analyze, emit
from .compose import compose
from .typed_spec import Interface


class NopFoldTests(unittest.TestCase):
    def test_visits(self):
        rows = listing(("cbz", 1, 10, 1), ("movz", 1, 0, 0, 7), ("nop",),
                       ("ldrPost", 1, 8, 0, 4), ("addShift", 1, 0, 4, 0, 7, 7),
                       ("subsImm", 1, 1, 1, 1, 0), ("nop",), ("condBranch", -4, 1),
                       ("orr", 1, 0, 7, 0, 31, 0), ("ret", 30),
                       ("movz", 1, 0, 0, 0), ("ret", 30))
        p = compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)
        plan = analyze(p, Interface(0, 0, 1))
        self.assertEqual({edge.kind: edge.cost for edge in p.paths},
                         {"skip": 3, "enter": 3, "back": 5, "exit": 7})
        self.assertEqual(plan.steps, "Loop.returnCost 3 3 (fun _ => 5) (fun _ => 7) n")
        self.assertIn("have eq2", emit(plan))
        self.assertIn("have eq6", emit(plan))

    def test_gcc_aligned_loop(self):
        # unsigned long total(const unsigned long *p, unsigned long n)
        # GCC -O2 -fno-tree-vectorize -falign-loops=32. The loop starts at
        # word 8. CBZ skips the four alignment NOPs and B.NE never revisits them.
        from ..encodings import decode
        from .compose import ENCODINGS

        words = (0xaa0003e4, 0xb40001a1, 0xd2800002, 0xd2800000,
                 0xd503201f, 0xd503201f, 0xd503201f, 0xd503201f,
                 0xf8627883, 0x91000442, 0x8b030000, 0xeb01005f,
                 0x54ffff81, 0xd65f03c0, 0xd2800000, 0xd65f03c0)
        rows = [decode("total", i, w, ENCODINGS) for i, w in enumerate(words)]
        p = compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)
        self.assertEqual({edge.kind: edge.words for edge in p.paths},
                         {"skip": (0, 1, 14, 15), "enter": tuple(range(8)),
                          "back": tuple(range(8, 13)), "exit": tuple(range(8, 14))})
        plan = analyze(p, Interface(0, 0, 1))
        self.assertEqual(plan.steps, "Loop.returnCost 4 8 (fun _ => 5) (fun _ => 6) n")

    def test_select_and_back_edge_read_different_comparisons(self):
        rows = listing(("cbz", 1, 12, 1), ("orr", 1, 0, 0, 0, 31, 2),
                       ("addShift", 1, 0, 1, 3, 0, 3), ("movz", 1, 0, 0, 0),
                       ("ldrPost", 1, 8, 2, 1), ("subsImm", 1, 31, 1, 0, 0), ("nop",),
                       ("csinc", 1, 0, 1, 0, 0), ("subsShift", 1, 0, 3, 0, 2, 31),
                       ("nop",), ("condBranch", -6, 1), ("ret", 30),
                       ("orr", 1, 0, 1, 0, 31, 0), ("jump", -2))
        p = compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)
        self.assertEqual((p.skeleton.comparison, p.skeleton.test), (8, 10))
        plan = analyze(p, Interface(0, 0, 1))
        self.assertEqual(plan.update("a", "x"), "(if x = 0#64 then a + 1 else a)")
        self.assertIn("have test7 : condHolds 0#4", emit(plan))
        self.assertEqual({edge.kind: edge.cost for edge in p.paths},
                         {"skip": 4, "enter": 4, "back": 7, "exit": 8})
