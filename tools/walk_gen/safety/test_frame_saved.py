# SPDX-License-Identifier: Apache-2.0
import unittest

from ..compose_cases import listing
from .compose import Gap
from .frame_saved import analyze
from .test_frame import down, up, save, restore, ret


class SavedTests(unittest.TestCase):
    def test_scalar_save(self):
        rows = listing(save, ("movz", 1, 0, 7, 19), ("movz", 1, 0, 9, 30), restore, ret)
        plan, facts = analyze(rows)
        self.assertEqual(plan.size, 16)
        self.assertEqual(facts[3].slots, {-16: 19, -8: 30})
        self.assertNotIn(19, facts[3].regs)
        self.assertEqual(facts[4].regs[19], 19)
        self.assertEqual(facts[4].regs[30], 30)
        self.assertFalse(facts[4].slots)

    def test_branch_merge(self):
        rows = listing(down, ("cbz", 1, 3, 0), ("strU", 1, 0, 31, 0), ("jump", 2),
                       ("strU", 1, 0, 31, 1), ("ldrU", 1, 0, 31, 0), up, ret)
        _, facts = analyze(rows)
        self.assertEqual(facts[5].slots, {-16: None})
        self.assertNotIn(0, facts[6].regs)

    def test_reject(self):
        load = ("ldrU", 1, 0, 31, 0)
        store = ("strU", 1, 0, 31, 0)
        for why, ops in [
                ("uninitialized", (down, load, up, ret)),
                ("uninitialized", (down, store, up, down, load, up, ret)),
                ("uninitialized", (down, ("cbz", 1, 2, 0), store, load, up, ret)),
                ("x19", (save, store, restore, ret)),
                ("x30", (save, ("strU", 1, 1, 31, 0), restore, ret)),
                ("x19", (save, ("cbz", 1, 3, 0), store, ("jump", -2), restore, ret)),
                ("64-bit", (save, ("strU", 0, 1, 31, 0), restore, ret)),
                ("x19", (("movz", 1, 0, 0, 19), ret))]:
            with self.subTest(ops=ops), self.assertRaisesRegex(Gap, why):
                analyze(listing(*ops))
