# SPDX-License-Identifier: Apache-2.0
"""Immediate argument projections must use the most recent write."""
import unittest

from .safety.equations import projections
from .test_safety_loop import ins, listing


def ordinary(*items):
    rows = listing(*items)
    snaps = [(j, {"ok_fields": ()}, (f"g{j}", "sp"), (f"g{j+1}", "sp"))
             for j in range(len(rows))]
    return projections(rows, (), snaps)


class Immediate(unittest.TestCase):
    def test_width(self):
        eq = ordinary(ins("movn", 0, 0, 1, 2), ins("movz", 1, 3, 7, 5))
        self.assertIn("g2[2] = 4294967294#64", eq.immediate(2, 2, 64))
        self.assertIn("g2[5].extractLsb' 0 32 = 0#32", eq.immediate(2, 5, 32))
        self.assertIn(f"g2[5] = {7 << 48}#64", eq.immediate(2, 5, 64))

    def test_stale(self):
        eq = ordinary(ins("movz", 0, 1, 2, 4), ins("addImm", 1, 4, 0, 2, 0))
        self.assertIn("= 131072#32", eq.immediate(1, 4, 32))
        for i, j, width in ((2, 4, 32), (0, 4, 32), (1, 5, 32), (1, 4, 8)):
            with self.assertRaises(ValueError):
                eq.immediate(i, j, width)
