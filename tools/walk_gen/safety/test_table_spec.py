# SPDX-License-Identifier: Apache-2.0
"""Check the page-one table declaration independently of machine code."""
import unittest

from . import table_spec

SOURCE = """layout Demo from image using AAPCS64
certify Demo.lookup (a : roTable U @ x4 fixed 1) (b : roTable BitVec 8 @ x2 fixed 256)
  (x : U32 @ x0) returns U32 @ x1 frame 0 keeps abi models lookup
"""


class TableHeader(unittest.TestCase):
    def test_shape(self):
        layout, functions = table_spec.interfaces(SOURCE)
        self.assertEqual(layout, "Demo")
        abi = functions["lookup"]
        self.assertEqual(abi.domain, "List (BitVec 64) → List (BitVec 8) → BitVec 32 → BitVec 32")
        self.assertEqual(abi.shape(), ["ValueShape.mk", ["list", "Arg",
            ["Arg.ro", 64, 4, ["Bound.fixed", 1]], ["Arg.ro", 8, 2, ["Bound.fixed", 256]],
            ["Arg.scalar", 32, 0]], 1, 0])

    def test_witness_padding(self):
        tables = (table_spec.Argument(8, 0, 1), table_spec.Argument(8, 1, 4095))
        self.assertEqual(table_spec.footprint(tables), ([0, 8], 4096, 2))

    def test_scalar_free(self):
        source = SOURCE.replace("(x : U32 @ x0) returns U32 @", "returns")
        self.assertEqual(table_spec.interfaces(source)[1]["lookup"].scalars, ())

    def test_rejected_headers(self):
        for old, new in (("x2", "x4"), ("x4", "x8"), ("x1", "x18"), ("b :", "a :"),
                         ("fixed 1", "length x6"), ("fixed 256", "fixed 0"), ("frame 0", "frame 8"),
                         ("BitVec 8", "BitVec 7"), ("fixed 1", f"fixed {2**52 + 1}"),
                         ("roTable U", "rwArray U"), ("models", "loop xs models")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                table_spec.interfaces(SOURCE.replace(old, new))

    def test_comments_do_not_select_tables(self):
        self.assertFalse(table_spec.declared("/- " + SOURCE + " -/"))
        self.assertFalse(table_spec.declared(SOURCE.replace("roTable", "roArray")))
