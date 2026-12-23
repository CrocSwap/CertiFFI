# SPDX-License-Identifier: Apache-2.0
"""Small header and dataflow tests for array reductions with scalar inputs."""
import unittest

from ..test_typed_spec import listing
from . import array_fold, matrix, typed_spec
from .compose import compose


SOURCE = """layout Demo from image using AAPCS64
certify Demo.n (xs : roArray U @ x3 length x5) (v : U @ x6)
  returns x0 frame 0 keeps abi loop xs.prefix p => f p v models f
"""


class ArrayParameters(unittest.TestCase):
    def test_positions(self):
        text = SOURCE.replace("(v : U @ x6)", "(v : U @ x6) (w : BitVec 64 @ x1)")
        a = typed_spec.interfaces(text, strict=True)[1]["n"]
        self.assertEqual(matrix.declared_shape(a),
                         ["WordArrayShape.mk", 3, 5, ["list", "Nat", 6, 1], 0, 0])
        spec = typed_spec.emit(listing(("ret", 30)), a, steps="1")
        self.assertIn("f xs s.regs.gpr[6] s.regs.gpr[1]", spec)
        self.assertIn("List (BitVec 64) → BitVec 64 → BitVec 64 → BitVec 64", spec)

    def test_roles(self):
        for old, new in [("x6", "x8"), ("x6", "x5"), ("x6", "x3"),
                         ("v : U", "v : U32"), ("length", "endAt")]:
            with self.subTest(new=new), self.assertRaisesRegex(ValueError, "roArray"):
                matrix.author(SOURCE.replace(old, new), "Test", 1)

    def test_diagnostic(self):
        for header, message in [
            ("(v : U @ x6) (xs : roArray U @ x3 length x5) returns x0", "array first"),
            ("(a : rwArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2) "
             "returns void disjoint a b", "disjoint clause"),
            ("(a : rwArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2) "
             "returns void overlap a b", "element width"),
            ("(p : woArray U @ x0 length x1) returns void", "value argument"),
            ("(p : rwArray U @ x0 length x1) returns void", "bound or source")]:
            with self.subTest(header=header), self.assertRaisesRegex(ValueError, message):
                matrix.author("layout Demo from image using AAPCS64\ncertify Demo.n "
                              + header + " frame 0 keeps abi models f\n", "Test", 1)

    def test_register_comparison(self):
        a = typed_spec.interfaces(SOURCE, strict=True)[1]["n"]
        for target in (4, 6):
            rows = listing(("movz", 1, 0, 0, 0), ("cbz", 1, 6, 5),
                           ("ldrPost", 1, 8, 3, target), ("subsShift", 1, 0, 6, 0, target, 31),
                           ("csinc", 1, 0, 1, 0, 0), ("subsImm", 1, 5, 5, 1, 0),
                           ("condBranch", -4, 1), ("ret", 30))
            p = compose(rows, inputs={3: "ptr", 5: "n", 6: "arg6"}, count_reg=5)
            if target == 6:
                with self.assertRaisesRegex(ValueError, "unchanged scalar"):
                    array_fold.analyze(p, a)
            else:
                text = array_fold.emit(array_fold.analyze(p, a))
                self.assertIn("CompareValue.sub_eq (.inr rfl) v2.g[4] v2.g[6]", text)
                self.assertIn("g[6] = s.regs.gpr[6]", text)
                self.assertIn("then v3.g[0] + 1 else v3.g[0]", text)
                self.assertIn("if a = v6 then", text)
