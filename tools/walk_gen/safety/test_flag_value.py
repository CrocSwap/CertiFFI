# SPDX-License-Identifier: Apache-2.0
"""Test actual source order, W/X width, flag selection and ZR operands."""
import unittest

from ..compose_cases import listing
from .compose import Gap
from .flag_value import operation, nzcv


class FlagValueTests(unittest.TestCase):
    def test_carry(self):
        for tag in ("adc", "sbc", "adcs", "sbcs"):
            for sf in (0, 1):
                row, = listing((tag, sf, 31, 2, 0))
                args = (0, row, "g", {2: "a"})
                expr, lemma = operation(*args, flags="f")
                wide = "true" if sf else "false"
                sub = "true" if tag.startswith("sbc") else "false"
                self.assertEqual(expr, f"(FlagValue.carry {wide} {sub} a 0#64 f).1")
                self.assertIn(f"AddSubCarry.{tag.capitalize()}.operands", lemma)
                if tag.endswith("s"):
                    out, eq = nzcv(*args, flags="f")
                    self.assertEqual(out, expr[:-1] + "2")
                    self.assertEqual(eq, lemma.replace("Prod.fst", "Prod.snd"))
                else:
                    with self.assertRaises(Gap):
                        nzcv(*args, flags="f")

    def test_select(self):
        for tag, bits in (("csel", "false false"), ("csinc", "true false"),
                          ("csinv", "false true"), ("csneg", "true true")):
            row, = listing((tag, 1, 7, 10, 3, 3))
            expr, lemma = operation(2, row, "g", {3: "n", 7: "m"}, flags="fl", pc="pc", sp="sp")
            self.assertEqual(expr, f"FlagValue.choose true {bits} 10#4 fl n m")
            self.assertIn(f"select_eq g pc sp {bits}", lemma)
            self.assertIn(f"Conditional.{tag.capitalize()}.operands", lemma)
            with self.assertRaisesRegex(Gap, "NZCV"):
                operation(2, row, "g", {}, flags=None)
            with self.assertRaisesRegex(Gap, "register 7"):
                operation(2, row, "g", {3: "n"}, flags="fl")
