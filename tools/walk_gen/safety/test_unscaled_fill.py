# SPDX-License-Identifier: Apache-2.0
"""Recomputed descending byte stores use the old count in both comparisons."""
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS, compose
from .map_fold import analyze, emit_reduction
from .map_spec import Map, Operand


def loop(dst=0, byte=1, count=2, unit=8, cursor=9, sf=0):
    return [("cbz", 1, 8, count), ("subsImm", 1, 31, count, 0, 0),
            ("addShift", 1, 0, count, 0, dst, cursor), ("csinc", sf, 31, 0, 31, unit),
            ("subsImm", 1, 31, count, 1, 0), ("sturb", -1, cursor, byte),
            ("subShift", 1, 0, unit, 0, count, count), ("condBranch", -6, 8),
            ("ret", 30)]


def plan(ops, dst=0, byte=1, count=2):
    rows = listing(*ops, encodings=ENCODINGS)
    program = compose(rows, inputs={dst: "dst", byte: "arg", count: "n"}, count_reg=count)
    abi = Map((Operand(0, "wo", 8, dst), Operand(1, "scalar", 8, byte)), count, False, True)
    return analyze(program, abi)


def emit(p):
    return emit_reduction(p, p.interface.lean_abi)


class UnscaledFill(unittest.TestCase):
    def test_two_comparisons(self):
        for regs in ((0, 1, 2, 8, 9), (7, 3, 6, 11, 15)):
            for sf in (0, 1):
                with self.subTest(regs=regs, sf=sf):
                    p = plan(loop(*regs, sf=sf), *regs[:3])
                    self.assertEqual({x.kind: x.cost for x in p.program.paths},
                                     {"skip": 2, "enter": 1, "back": 7, "exit": 8})
                    self.assertEqual(p.program.skeleton.comparison, 4)
                    src = emit(p)
                    self.assertEqual(p.program.render(p.program.paths[2], image_type="Image", base="img.PaintPC",
                                                      finish=True).count("ByteAccess.recordSturb"), 1)
                    self.assertEqual(src.count("FlagValue.nonzeroUnit"), 2)
                    self.assertEqual(src.count("FlagValue.moreThanOne"), 2)
                    for kind in ("back", "exit"):
                        proof = src.split(f"theorem {kind}Path ", 1)[1].split("\n\n", 1)[0]
                        self.assertIn("(hi : i+1", proof)
                        self.assertIn("FlagValue.moreThanOne", proof)
                        self.assertIn("simp [hi]", proof)
                    self.assertIn("rw [count1]", src)
                    self.assertIn("_ count4]", src)
                    self.assertIn("have keep" + str(regs[2]), src)

    def test_store_can_precede_continuation_test(self):
        ops = loop()
        ops[4], ops[5] = ops[5], ops[4]
        p = plan(ops)
        self.assertEqual(p.program.skeleton.comparison, 5)
        self.assertIn("_ count5]", emit(p))

    def test_mutations(self):
        for i, replacement in ((1, ("subsImm", 1, 31, 1, 0, 0)),
                               (2, ("addShift", 1, 0, 2, 1, 0, 9)),
                               (3, ("csinc", 0, 31, 1, 31, 8)),
                               (4, ("subsImm", 1, 31, 2, 2, 0)),
                               (5, ("sturb", -2, 9, 1)), (5, ("sturb", -1, 9, 8)),
                               (6, ("subShift", 1, 0, 8, 1, 2, 2)),
                               (7, ("condBranch", -6, 1))):
            with self.subTest(replacement=replacement), self.assertRaises(ValueError):
                ops = loop()
                ops[i] = replacement
                plan(ops)
