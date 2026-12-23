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
