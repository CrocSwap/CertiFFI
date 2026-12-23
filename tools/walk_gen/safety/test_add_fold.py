# SPDX-License-Identifier: Apache-2.0
"""The store must consume both current words even if the spans alias."""
from dataclasses import replace
import unittest

from ..compose_cases import listing
from .add_fold import Arrays, analyze, emit
from .compose import compose, ENCODINGS
from .loop_skeleton import Unsupported


def build(ops, abi):
    rows = listing(*ops, encodings=ENCODINGS)
    return compose(rows, count_reg=abi.length, inputs={
        abi.target: "dst", abi.source: "src", abi.length: "n"})


def forward(a, reverse=False):
    reads = [("ldrPost", 0, 4, a.source, 8), ("ldrU", 0, 0, a.target, 9)]
    if reverse:
        reads.reverse()
    return [("cbz", 1, 7, a.length), *reads,
            ("subsImm", 1, a.length, a.length, 1, 0),
            ("addShift", 0, 0, 8, 0, 9, 8), ("strPost", 0, 4, a.target, 8),
            ("condBranch", -5, 1), ("ret", 30)]


class AddTests(unittest.TestCase):
    def test_live_order(self):
        for abi in (Arrays(0, 1, 2), Arrays(5, 6, 7)):
            for reverse in (False, True):
                p = build(forward(abi, reverse), abi)
                text = emit(analyze(p, abi), "Check")
                for rule in ("mem.operands hi", "mem.step hi ha hb", "finalView.output",
                             "WordOutput", "selectors (initial s).V", "Loop.joinReturn"):
                    self.assertIn(rule, text)
                self.assertNotIn("Apart", text)
                with self.assertRaises(Unsupported):
                    analyze(replace(p, windows={}), abi)

    def test_wrong_data(self):
        abi = Arrays(0, 1, 2)
        for op in (("addShift", 0, 0, 9, 0, 9, 8),
                   ("addShift", 1, 0, 8, 0, 9, 8),
                   ("addShift", 0, 0, 8, 1, 9, 8)):
            ops = forward(abi)
            ops[4] = op
            with self.assertRaisesRegex(Unsupported, "both current words"):
                analyze(build(ops, abi), abi)
        ops = forward(abi)
        ops[5] = ("strPost", 0, 4, 0, 9)
        with self.assertRaisesRegex(Unsupported, "wrong sum"):
            analyze(build(ops, abi), abi)

    def test_indexed(self):
        abi = Arrays(0, 1, 2)
        ops = [("cbz", 1, 9, 2), ("movz", 1, 0, 0, 3),
               ("ldrReg", 0, 3, 3, 1, 0, 4), ("ldrReg", 0, 3, 3, 1, 1, 5),
               ("addShift", 0, 0, 5, 0, 4, 4), ("strReg", 0, 3, 3, 1, 0, 4),
               ("addImm", 1, 3, 3, 1, 0), ("subsShift", 1, 0, 3, 0, 2, 31),
               ("condBranch", -6, 1), ("ret", 30)]
        plan = analyze(build(ops, abi), abi)
        self.assertTrue(plan.indexed)
        self.assertIn("regOff_uxtx", emit(plan, "Check"))
        for loads in (ops[2:4], ops[2:4][::-1]):
            for add, store in ((31, 31), (31, 4), (4, 31)):
                bad = ops[:2] + loads + [("addShift", 0, 0, 5, 0, 4, add),
                                         ("strReg", 0, 3, 3, 1, 0, store)] + ops[6:]
                with self.assertRaisesRegex(Unsupported, "discarded word|wrong sum"):
                    analyze(build(bad, abi), abi)
        ops[5] = ("strReg", 0, 3, 3, 1, 1, 4)
        with self.assertRaisesRegex(Unsupported, "destination"):
            analyze(build(ops, abi), abi)
