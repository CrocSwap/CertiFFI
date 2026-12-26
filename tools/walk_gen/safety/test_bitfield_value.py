# SPDX-License-Identifier: Apache-2.0
"""Check operand order and substitution independently of proof rendering."""
import re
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
                rule = {"ubfm": "unsignedField", "sbfm": "signedField", "bfm": "insertField"}[tag]
                self.assertIn(f"Scalar.{rule}", proof)
                self.assertNotIn("Scalar.", expr)
                self.assertNotIn("⟨", expr)
                self.assertIn("BitVec.rotateRight", expr)
                self.assertEqual("dst" in expr, tag == "bfm")
                self.assertEqual("getLsbD" in expr, tag == "sbfm")
                if tag == "bfm":
                    with self.assertRaisesRegex(Gap, "unbound register 3"):
                        self.value(tag, args, values={1: "src"})
                else:
                    self.value(tag, args, values={1: "src"})

    def test_extract_and_shift_order(self):
        for sf, wide in ((0, "false"), (1, "true")):
            expr, _ = self.value("extr", (sf, sf, 2, 19, 1, 3))
            self.assertIn("BitVec.extractLsb' 19", expr)
            self.assertLess(expr.index("src"), expr.index("count"))
            self.assertIn(" ++ ", expr)
            rot, proof = self.value("extr", (sf, sf, 1, 19, 1, 3))
            self.assertIn("BitVec.rotateRight", rot)
            self.assertIn("Scalar.extractRotate", proof)
            expr, _ = self.value("rev", (sf, sf, 31, 3), values={})
            self.assertEqual(expr, f"Scalar.reverseValue {wide} 0#64")
            for tag in SHIFTS:
                expr, proof = self.value(tag, (sf, 2, 1, 3))
                self.assertIn(f"VariableShift.{tag.capitalize()}.operands", proof)
                self.assertIn("BitVec.toNat", expr)
                self.assertIn(f"% {64 if sf else 32}", expr)
                self.assertLess(expr.index("src"), expr.index("count"))
                self.assertNotIn("Scalar.", expr)
                expr, _ = self.value(tag, (sf, 31, 31, 3), values={})
                self.assertEqual(expr.count("0#64"), 2)

    def test_bytes_of_each_half_word(self):
        """REV16 on numbers, against a reversal that is written another way, and never the value of REV or REV32."""
        for sf, size, rule in ((0, 4, "Scalar.reverse16W regs 1"), (1, 8, "Scalar.reverse16X regs 1")):
            expr, proof = self.value("rev16", (sf, 1, 3))
            self.assertEqual(proof, rule)
            starts = [int(n) for n in re.findall(r"\.extractLsb' (\d+) 8", expr)]
            self.assertEqual(expr.count("src"), size)
            self.assertEqual("BitVec.setWidth 32 src" in expr, not sf)
            data = bytes(range(1, size + 1))
            x = int.from_bytes(data, "little")
            result = bytes(x >> at & 255 for at in starts)  # From the high end, as `++` joins them.
            wanted = b"".join(data[i:i + 2][::-1] for i in range(0, size, 2))
            self.assertEqual(result[::-1], wanted)
            for other in (size, 4):  # REV, and REV32 on an X register.
                self.assertNotEqual(wanted, b"".join(data[i:i + other][::-1] for i in range(0, size, other)))
            self.assertEqual(self.value("rev16", (sf, 31, 3), values={})[0].count("0#64"), size)
            with self.assertRaisesRegex(Gap, "unbound register 1"):
                self.value("rev16", (sf, 1, 3), values={})

    def test_unsigned_shift_aliases(self):
        for sf, width in ((0, 32), (1, 64)):
            for k in range(width):
                for r, s, op in ((k, width - 1, ">>>"), ((width - k) % width, width - k - 1, "<<<")):
                    value, proof = self.value("ubfm", (sf, sf, r, s, 1, 1))
                    self.assertIn("Scalar.shiftAlias", proof)
                    self.assertTrue(proof.startswith("(congrArg ") and proof.endswith(" :)"))
                    self.assertEqual("BitVec.setWidth 32" in value, not sf)
                    if k:
                        self.assertIn(f"{op} ({k} : Nat)", value)
                    else:
                        self.assertNotIn(">>>", value)
                        self.assertNotIn("<<<", value)
            expr, _ = self.value("bfm", (sf, sf, 5, width - 1, 1, 3))
            self.assertIn("BitVec.rotateRight", expr)

    def test_signed_aliases_have_no_masks(self):
        value, proof = self.value("sbfm", (1, 1, 63, 63, 1, 3))
        self.assertEqual(value, "BitVec.sshiftRight src 63")
        self.assertIn("Scalar.signedShift", proof)
        value, _ = self.value("sbfm", (0, 0, 5, 31, 1, 3))
        self.assertEqual(value, "BitVec.setWidth 64 (BitVec.sshiftRight (BitVec.setWidth 32 src) 5)")
        value, proof = self.value("sbfm", (1, 1, 0, 31, 1, 3))
        self.assertEqual(value, "BitVec.signExtend 64 (BitVec.setWidth 32 src)")
        self.assertIn("Scalar.signedLow", proof)

    def test_masks_and_sign_source(self):
        value, _ = self.value("ubfm", (1, 1, 4, 11, 1, 3))
        self.assertEqual(value, "(BitVec.rotateRight src 4) &&& 255#64")
        value, _ = self.value("bfm", (1, 1, 60, 3, 1, 3))
        self.assertEqual(value, "(dst &&& ~~~240#64) ||| ((BitVec.rotateRight src 60) &&& 240#64)")
        value, _ = self.value("sbfm", (0, 0, 28, 3, 1, 3))
        self.assertIn("BitVec.getLsbD (BitVec.setWidth 32 src) 3 then ~~~255#32", value)
        self.assertIn("&&& 240#32", value)

    def test_extract_uses_register_identity(self):
        value, _ = self.value("extr", (1, 1, 2, 19, 1, 3), {1: "x", 2: "x"})
        self.assertEqual(value, "BitVec.extractLsb' 19 64 (x ++ x)")

    def test_reserved_width(self):
        for tag in (*FIELDS, "extr"):
            for args in ((1, 0, 2, 3), (0, 1, 2, 3), (0, 0, 2, 32)):
                with self.assertRaisesRegex(Gap, "reserved bitfield or extract width"):
                    self.value(tag, (*args, 1, 3))
        for tag in FIELDS:
            with self.assertRaisesRegex(Gap, "reserved bitfield or extract width"):
                self.value(tag, (0, 0, 32, 3, 1, 3))
