# SPDX-License-Identifier: Apache-2.0
"""Check the incoming operands and reaching NZCV definition on scalar paths."""
import unittest

from ..compose_cases import listing
from . import flag_value, scalar
from .compose import ENCODINGS, Gap, compose
from .typed_spec import Interface


class ProducerTests(unittest.TestCase):
    def test_conditions(self):
        for cond in range(16):
            self.assertEqual(flag_value.condition(cond, "f"), f"condHolds {cond}#4 f")
        for cond, flags in ((-1, "f"), (16, "f"), (1, None)):
            with self.assertRaises(ValueError):
                flag_value.condition(cond, flags)

    def test_arithmetic(self):
        for sf, a, b, w in ((0, "(BitVec.setWidth 32 a)", "(BitVec.setWidth 32 b)", 32),
                            (1, "a", "b", 64)):
            for tag, sub in (("adds", "false"), ("subs", "true")):
                for op, rhs in [((tag+"Imm", sf, 3, 1, 2, 1), f"8192#{w}"),
                                ((tag+"Shift", sf, 0, 2, 0, 1, 3), b),
                                ((tag+"Shift", sf, 1, 2, 4, 1, 3), f"({b} >>> (4 : Nat))")]:
                    row, = listing(op, encodings=ENCODINGS)
                    args = 0, row, "g", {1: "a", 2: "b"}
                    flags, proof = flag_value.nzcv(*args, flags=None)
                    self.assertEqual(flags, f"FlagValue.arithmetic {sub} {a} {rhs}")
                    self.assertIn("g[1]", proof)
                    self.assertEqual(flag_value.operation(*args, flags=None), scalar.operation(*args))

    def test_test_and_extended_compare(self):
        for op, expected in (
                (("andsImm", 0, 0, 0, 3, 1, 31), "FlagValue.logical ((BitVec.setWidth 32 a) &&& 15#32)"),
                (("andsShift", 1, 0, 31, 0, 1, 31), "FlagValue.logical (a &&& 0#64)"),
                (("subsExtend", 1, 2, 2, 0, 31, 31),
                 "FlagValue.arithmetic true base (AddSubExtend.regValue (AddSubExtend.kind 2) 0 b)")):
            row, = listing(op, encodings=ENCODINGS)
            args = 0, row, "g", {1: "a", 2: "b"}
            self.assertEqual(flag_value.nzcv(*args, flags=None, sp="base")[0], expected)


def render(*ops):
    rows = listing(*ops, ("ret", 30), encodings=ENCODINGS)
    return scalar.emit(rows, Interface(0, 0), compose(rows, inputs={0: "x"}))


class ThreadTests(unittest.TestCase):
    def test_compare_only_and_cset(self):
        text = render(("subsImm", 1, 31, 0, 0, 0), ("csinc", 0, 31, 1, 31, 0))
        self.assertIn("let f0 : BitVec 4 := FlagValue.arithmetic true x 0#64", text)
        self.assertIn("FlagValue.choose false true false 1#4 f0 0#64 0#64", text)
        self.assertNotIn("let v0", text)
        self.assertIn("have write0", text)

    def test_preserve_until_overwrite(self):
        text = render(("subsImm", 0, 31, 0, 1, 0), ("movz", 1, 0, 3, 1),
                      ("csinc", 1, 1, 1, 1, 0), ("csel", 1, 31, 0, 0, 0))
        self.assertIn("1#4 f0 v1 v1", text)
        self.assertIn("0#4 f0 v2 0#64", text)
        self.assertEqual(text.count(":= flags0"), 2)
        text = render(("subsImm", 1, 31, 0, 0, 0), ("andsShift", 0, 0, 0, 0, 0, 31),
                      ("csinc", 1, 0, 1, 0, 0))
        model, proof = text.split("theorem prove")
        self.assertNotIn("let f0", model)
        self.assertIn("let f0", proof)
        self.assertIn("1#4 f1 x x", model)

    def test_simultaneous_destinations(self):
        text = render(("addsImm", 1, 0, 0, 3, 0), ("adcs", 1, 0, 0, 0), ("sbc", 1, 31, 0, 0))
        model = text.split("theorem prove")[0]
        self.assertIn("FlagValue.arithmetic false x 3#64", model)
        self.assertEqual(model.count("FlagValue.carry true false v0 v0 f0"), 2)
        self.assertIn("FlagValue.carry true true v1 0#64 f1", model)

    def test_dead_results(self):
        text = render(("subsImm", 0, 0, 0, 1, 0), ("csinc", 0, 31, 0, 31, 0))
        model = text.split("theorem prove")[0]
        self.assertNotIn("let v0", model)
        self.assertIn("let f0", model)
        text = render(("subsImm", 0, 31, 0, 1, 0), ("movz", 1, 0, 2, 0))
        self.assertIn("scalarValue (_x", text)
        self.assertNotIn("let f0", text.split("theorem prove")[0])

    def test_no_invented_flags_or_join(self):
        with self.assertRaisesRegex(Gap, "NZCV"):
            render(("csinc", 1, 31, 0, 31, 0))
        with self.assertRaises(ValueError):
            render(("cbz", 1, 2, 0), ("subsImm", 1, 31, 0, 0, 0),
                   ("csinc", 1, 31, 1, 31, 0))

    def test_nop_preserves_reaching_flags(self):
        cmp = ("subsImm", 1, 31, 0, 0, 0)
        cset = ("csinc", 0, 31, 1, 31, 0)
        nop = ("nop",)
        model, proof = render(cmp, nop, nop, cset).split("theorem prove")
        self.assertIn("1#4 f0 0#64 0#64", model)
        self.assertIn("have incoming3", proof)
        self.assertIn(":= flags0", proof)
        for i in (1, 2):
            self.assertIn(f"have write{i}", proof)
        model, proof = render(cmp, nop, ("andsShift", 0, 0, 0, 0, 0, 31),
                              nop, cset).split("theorem prove")
        self.assertNotIn("let f0", model)
        self.assertIn("1#4 f2 0#64 0#64", model)
        self.assertIn(":= flags2", proof)
        with self.assertRaisesRegex(Gap, "NZCV"):
            render(nop, cset)
