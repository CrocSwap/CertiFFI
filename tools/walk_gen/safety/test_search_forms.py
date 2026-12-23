# SPDX-License-Identifier: Apache-2.0
"""Decoded search instructions, their incoming operands and recorded effects."""
import unittest

from ..compose_cases import listing
from ..ct0_widths import width
from ..region_windows import _memory
from . import flag_value
from .compose import compose
from .compose_listing import emit
from .transfer import memory, writes, writes_flags


class SearchForms(unittest.TestCase):
    def test_search_words(self):
        rows = listing(("ldrhPost", 2, 0, 8), ("ldrhPost", 2, 1, 9),
                       ("bicsShift", 1, 0, 9, 0, 8, 31),
                       ("addsImm", 0, 31, 8, 11, 0), ("ret", 30))
        self.assertEqual([r.tag for r in rows], ["ldrhPost", "ldrhPost", "bicsShift", "addsImm", "ret"])
        self.assertEqual([writes(r) for r in rows[:-1]], [{0, 8}, {1, 9}, set(), set()])
        self.assertEqual([writes_flags(r) for r in rows[:-1]], [False, False, True, True])
        proof = emit(compose(rows), "Search")
        for term in ("stepLdrhPostTimed", "stepBicsShiftTimed", "stepAddsImmTimed",
                     "(size := 2)", "(span0).aligned", "Recorded.noData", "ByteAccess.recordAt"):
            self.assertIn(term, proof)

    def test_halfword(self):
        for offset in (-256, -1, 0, 2, 255):
            for base, dst in ((3, 2), (31, 2), (3, 31), (31, 31)):
                rows = listing(("ldrhPost", offset, base, dst), ("ret", 30))
                row = rows[0]
                self.assertEqual(memory(row), (base, 2, (dst,), 0, offset))
                self.assertEqual(_memory(row), (base, 0, 2))
                self.assertEqual(width(row), 2)
                with self.assertRaises(ValueError):
                    width(row, 1)
                proof = emit(compose(rows), "Half")
                self.assertEqual("stack0 :" in proof, base == 31)
                self.assertIn("loadVal 16 32 false", proof)
                self.assertIn(f"BitVec.ofInt 64 ({offset})", proof)
        with self.assertRaisesRegex(ValueError, "writeback overlap"):
            listing(("ldrhPost", 2, 8, 8))

    def test_extended_flag_proof_agrees_with_instruction(self):
        for sf in (0, 1):
            for tag, sub in (("addsExtend", "false"), ("subsExtend", "true")):
                row, = listing((tag, sf, 2, 2, 0, 1, 31))
                value, proof = flag_value.nzcv(0, row, "g", {1: "a", 2: "b"}, flags=None)
                self.assertIn(f"FlagValue.arithmetic {sub}", value)
                self.assertIn(f"change FlagValue.arithmetic {sub}", proof)
                self.assertIn(f"extendedValue {sub}", proof)

    def test_flags(self):
        for sf in (0, 1):
            for kind in range(4):
                row, = listing(("bicsShift", sf, kind, 2, (32 << sf)-1, 1, 31))
                value, proof = flag_value.nzcv(0, row, "g", {1: "a", 2: "b"}, flags=None)
                self.assertIn("&&& ~~~", value)
                self.assertIn("LogicalOp_AND true", proof)
                self.assertFalse(writes(row))
            for op in (("addsImm", sf, 31, 1, 11, 0),
                       ("addsShift", sf, 0, 2, 2, 1, 31),
                       ("addsExtend", sf, 2, 2, 4, 31, 31)):
                row, = listing(op)
                value, _ = flag_value.nzcv(0, row, "g", {1: "a", 2: "b"}, flags=None, sp="base")
                self.assertIn("FlagValue.arithmetic false", value)
                self.assertFalse(writes(row))
                if row.tag == "addsExtend":
                    self.assertIn("base", value)
        with self.assertRaisesRegex(ValueError, "reserved W shift"):
            listing(("bicsShift", 0, 1, 2, 32, 1, 0))
        with self.assertRaisesRegex(ValueError, "reserved extended shift"):
            listing(("addsExtend", 1, 2, 2, 5, 1, 31))
