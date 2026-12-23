# SPDX-License-Identifier: Apache-2.0
"""Pure model types and obligations, independent of loop and pointer layout."""
import unittest

from .map_fold import domain, value_goal
from .map_plan import Plan
from .test_map_fold import shape, source


class MapModelTests(unittest.TestCase):
    def test_resize(self):
        for src, dst in [(8, 32), (32, 8), (8, 64), (64, 8)]:
            with self.subTest(src=src, dst=dst):
                a = shape("wo", dst, source(1, src, 1))
                plan = Plan(None, a, False, (), f"BitVec.setWidth {dst} e1", frozenset({1}))
                self.assertEqual(domain(a),
                                 (f"Nat → List (BitVec {src}) → List (BitVec {dst})",
                                  "xs.count xs.l1"))
                self.assertEqual(value_goal(plan),
                                 (f"∀ (l1 : List (BitVec {src})), "
                                  f"l1.map (fun e1 => BitVec.setWidth {dst} e1) = f l1.length l1",
                                  "xs.l1"))
