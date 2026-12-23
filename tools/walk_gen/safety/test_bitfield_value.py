# SPDX-License-Identifier: Apache-2.0
"""Check operand order and substitution independently of proof rendering."""
import unittest
from types import SimpleNamespace

from .bitfield_value import FIELDS, SHIFTS, operation
from .compose import Gap


class BitfieldValueTests(unittest.TestCase):
    def value(self, tag, fields, values=None):
        row = SimpleNamespace(tag=tag, fields=fields)
        return operation(2, row, "regs", {1: "src", 2: "count", 3: "dst"} if values is None else values)

    def test_field_destination(self):
        for tag in FIELDS:
            for sf in (0, 1):
                args = (sf, sf, 7, 4, 1, 3)
                expr, proof = self.value(tag, args)
                flags = {"ubfm": "false true", "sbfm": "true true", "bfm": "false false"}[tag]
                self.assertIn(f"fieldValue {flags}", expr)
                self.assertIn(f"fieldStep regs {flags}", proof)
                self.assertTrue(expr.endswith(" dst src" if tag == "bfm" else " 0#64 src"))
                if tag == "bfm":
                    with self.assertRaisesRegex(Gap, "unbound register 3"):
                        self.value(tag, args, values={1: "src"})
                else:
                    self.value(tag, args, values={1: "src"})

    def test_extract_and_shift_order(self):
        for sf, wide in ((0, "false"), (1, "true")):
            expr, _ = self.value("extr", (sf, sf, 2, 19, 1, 3))
            self.assertTrue(expr.endswith(" src count"))
            expr, _ = self.value("rev", (sf, sf, 31, 3), values={})
            self.assertEqual(expr, f"Scalar.reverseValue {wide} 0#64")
            for tag in SHIFTS:
                expr, proof = self.value(tag, (sf, 2, 1, 3))
                self.assertIn(f"VariableShift.{tag.capitalize()}.operands", proof)
                self.assertTrue(expr.endswith(f" {wide} src count"))
                expr, _ = self.value(tag, (sf, 31, 31, 3), values={})
                self.assertTrue(expr.endswith(" 0#64 0#64"))

    def test_unsigned_shift_aliases(self):
        for sf, width in ((0, 32), (1, 64)):
            for k in range(width):
                for r, s, op in ((k, width - 1, ">>>"), ((width - k) % width, width - k - 1, "<<<")):
                    value, proof = self.value("ubfm", (sf, sf, r, s, 1, 1))
                    self.assertIn("Scalar.shiftAlias", proof)
                    self.assertEqual("WordResult.low" in value, not sf)
                    if k:
                        self.assertIn(f"{op} ({k} : Nat)", value)
                    else:
                        self.assertNotIn(">>>", value)
                        self.assertNotIn("<<<", value)
            for tag in ("bfm", "sbfm"):
                expr, _ = self.value(tag, (sf, sf, 5, width - 1, 1, 3))
                self.assertIn("Scalar.fieldValue", expr)
