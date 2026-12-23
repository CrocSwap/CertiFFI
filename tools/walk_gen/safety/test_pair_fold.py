# SPDX-License-Identifier: Apache-2.0
"""Synthetic coverage for two independent cursors, guards and result lineage."""
from dataclasses import replace
import unittest

from ..compose_cases import compare_bytes, listing
from .compose import compose
from .pair_fold import emit


def program(ops):
    return compose(listing(*ops), inputs={6: "left", 7: "right", 8: "n"}, count_reg=8)


def render(p, left=6, right=7, length=8, result=6):
    return emit(p, "Compare", left=left, right=right, length=length, result=result)


class PairTests(unittest.TestCase):
    def test_independent_fetch_order_and_registers(self):
        for a, b in ((10, 11), (14, 16), (1, 0), (17, 2)):
            for swap in (False, True):
                with self.subTest(a=a, b=b, swap=swap):
                    ops = compare_bytes(a=a, b=b)
                    if swap:
                        ops[1], ops[2] = ops[2], ops[1]
                    p = program(ops)
                    text = render(p)
                    self.assertIn("let d1 := xs." + ("right" if swap else "left"), text)
                    self.assertIn(f"Loop.byteDifference v2.g {a} {b} {a}", text)
                    self.assertIn("Loop.returnCost 4 1 (fun _ => 6)", text)
                    self.assertIn("Loop.joinFirst", text)
                    for j, path in enumerate(p.paths):
                        callee = "finish" if path.returns else "body"
                        self.assertIn(f"path{j}.{callee} l good det", text)

    def test_additional_move_and_distinct_destination(self):
        ops = compare_bytes()
        ops.insert(-1, ("orr", 0, 0, 6, 0, 31, 4))
        text = render(program(ops), result=4)
        self.assertIn("Loop.returnCost 5 1 (fun _ => 6) (fun i => if hit xs i then 7 else 10)", text)
        self.assertIn("WordResult.low dst.regs.gpr[4]", text)

    def test_reject_invalid_effects(self):
        for j, bad in ((1, ("ldrbPost", 2, 6, 10)), (1, ("ldrbPost", 1, 6, 6)),
                       (2, ("ldrbPost", 1, 7, 10)), (3, ("subsShift", 0, 0, 10, 0, 11, 10)),
                       (3, ("subsShift", 1, 0, 11, 0, 10, 10)), (4, ("condBranch", 4, 0)),
                       (5, ("subsImm", 1, 8, 8, 2, 0)), (6, ("condBranch", -5, 0)),
                       (7, ("orr", 0, 0, 31, 0, 31, 11)), (8, ("orr", 0, 0, 11, 0, 31, 6))):
            ops = compare_bytes()
            ops[j] = bad
            with self.subTest(word=j, replacement=bad), self.assertRaises(ValueError):
                render(program(ops))

    def test_reject_stale_or_wrong_roles(self):
        p = program(compare_bytes())
        for invalid in (replace(p, paths=p.paths[:-1]), replace(p, windows={}),
                        replace(p, writes=frozenset())):
            with self.assertRaisesRegex(ValueError, "stale pair program"):
                render(invalid)
        for kw in (dict(left=7), dict(left=7, right=6), dict(right=8), dict(length=3),
                   dict(result=5), dict(result=18)):
            with self.subTest(kw=kw), self.assertRaises(ValueError):
                render(p, **kw)
