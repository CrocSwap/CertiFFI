# SPDX-License-Identifier: Apache-2.0
import unittest

from .encodings import Row
from .function_entry import pointers
from .function_spec import Buffer, FunctionSpec


class PointerTests(unittest.TestCase):
    def test_unsigned_store_preserves_base_and_source(self):
        caller = FunctionSpec("caller", (Buffer("src", 1, 32, "r", 8),), 400, ())
        for tag in ("strU", "strbU"):
            with self.subTest(tag=tag):
                rows = [Row(0, "subImm", (1, 31, 31, 400, 0), "next", (1,)),
                        Row(0, "addImm", (1, 0, 31, 96, 0), "next", (2,)),
                        Row(0, tag, (1, 46, 31, 1) if tag == "strU" else (46, 31, 1), "next", (3,)),
                        Row(0, "bl", (1,), "call", (4, 4)),
                        Row(0, "ret", (), "indirect", ())]
                self.assertEqual(pointers(caller, rows, 3, 512),
                                 {31: (None, 112), 0: (None, 208), 1: (1, 0)})
                rows[2] = Row(0, "strPost", (1, 8, 31, 1), "next", (3,))
                with self.assertRaisesRegex(ValueError, "unsupported pointer transfer"):
                    pointers(caller, rows, 3, 512)
