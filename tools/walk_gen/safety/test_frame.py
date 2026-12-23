# SPDX-License-Identifier: Apache-2.0
import unittest

from ..compose_cases import listing
from .compose import Gap
from .frame import Access, infer
from .test_loop_paths import ret

down = ("subImm", 1, 31, 31, 16, 0)
up = ("addImm", 1, 31, 31, 16, 0)
save = ("stpPre", 1, -2, 30, 31, 19)
restore = ("ldpPost", 1, 2, 30, 31, 19)


class Frames(unittest.TestCase):
    def test_spilled_leaf(self):
        rows = listing(save, down, ("strU", 1, 1, 31, 0), ("ldrU", 1, 1, 31, 1),
                       up, restore, ret)
        plan = infer(rows)
        self.assertEqual(plan, infer(rows, 32))
        self.assertEqual(plan.depth, dict(enumerate([0, 16, 32, 32, 32, 16, 0])))
        self.assertEqual(plan.accesses, {
            0: Access(-16, 8, (19, 30), True, 16),
            2: Access(-24, 8, (0,), True, 32),
            3: Access(-24, 8, (1,), False, 32),
            5: Access(-16, 8, (19, 30), False, 16)})
        for size in (0, 16, 24, 48):
            with self.assertRaises(Gap):
                infer(rows, size)

    def test_bypass_and_loop(self):
        rows = listing(("cbz", 1, 5, 0), save, ("subImm", 1, 0, 0, 1, 0),
                       ("cbnz", 1, -1, 0), restore, ret)
        self.assertEqual(infer(rows).size, 16)
        self.assertEqual(infer(listing(ret, down)).size, 0)
        self.assertEqual(infer(listing(("cbz", 1, 3, 0), save, restore, ret)).size, 16)

    def test_indexed(self):
        from types import SimpleNamespace
        for tag in ("strReg", "ldrReg"):
            rows = listing(down, (tag, 1, 2, 3, 1, 31, 1), up, ret)
            with self.assertRaisesRegex(Gap, "only the two-slot fill and lookup"):
                infer(rows)
            bound = SimpleNamespace(reg=2, count=2)
            plan = infer(rows, index_bound=lambda rows, i: bound)
            self.assertEqual(plan.accesses[1], Access(-16, 8, (1,), tag == "strReg", 16, bound))
            for reg, n in [(1, 2), (2, 0), (2, 3)]:
                with self.assertRaisesRegex(Gap, "outside"):
                    infer(rows, index_bound=lambda rows, i: SimpleNamespace(reg=reg, count=n))

    def test_reject(self):
        for why, ops in [
                ("join", (down, ("cbnz", 1, -1, 0), up, ret)),
                ("join", (("cbz", 1, 2, 0), down, ("nop",), ret)),
                ("entry SP", (down, ret)),
                ("entry SP", (down, ("cbz", 1, 3, 0), up, ret, ret)),
                ("above entry", (up, ret)),
                ("outside", (restore, ret)),
                ("outside", (down, ("stp", 1, 1, 30, 31, 19), up, ret)),
                ("misaligned", (("subImm", 1, 31, 31, 8, 0), ret)),
                ("escaping", (("addImm", 1, 0, 31, 0, 0), ret)),
                ("dynamic", (("addImm", 1, 31, 0, 0, 0), ret)),
                ("no reachable", (("jump", 0),))]:
            with self.subTest(ops=ops), self.assertRaisesRegex(Gap, why):
                infer(listing(*ops))
