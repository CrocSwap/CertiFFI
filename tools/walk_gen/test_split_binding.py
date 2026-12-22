# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .emit_block import BasicBlock
from .encodings import Row
from .function_binding import block_loads, pointer_proofs, scalar_argument, split_stack
from .function_entry import emit_binding
from .function_spec import Buffer, FunctionSpec, Scalar


class SplitBindingTests(unittest.TestCase):
    def setUp(self):
        self.parent = FunctionSpec("parent", (), 112, ())
        self.child = FunctionSpec("child", (Buffer("out", 0, 16, "w", 8),
                                            Buffer("in", 1, 16, "r", 8)), 48, ("out",))
        self.rows = [
            Row(29, "stpPre", (1, 124, 30, 31, 29), "next", (1,)),
            Row(29, "addImm", (1, 29, 31, 0, 0), "next", (2,)),
            Row(31, "subImm", (1, 31, 31, 80, 0), "next", (3,)),
            Row(0, "subImm", (1, 0, 29, 32, 0), "next", (4,)),
            Row(1, "addImm", (1, 1, 31, 8, 0), "next", (5,)),
            Row(0, "bl", (3,), "call", (8,6)),
            Row(0, "ret", (), "indirect", ())]
        self.block = BasicBlock(0, 0, 5, "fall")

    def test_sp_at_each_definition(self):
        code = emit_binding(self.parent, self.child, self.rows, 5, 48)
        self.assertIn("have savedSP : b0_sp_1", code)
        self.assertIn("b0_sp_3,subImm_sp_val,savedSP", code)
        self.assertIn("snap.sp = a.stack + 48#64", code)
        self.assertIn("snap.g[0] = a.stack + 96#64", code)
        self.assertIn("p + 0#64) (savedSP)", code)
        self.assertIn("snap.g[1] = a.stack + 56#64", code)
        self.assertIn("p + 8#64) (stack)", code)
        with self.assertRaisesRegex(ValueError, "incorrect stack origin"):
            pointer_proofs(self.parent, self.child, self.rows, 5, 160, self.block,
                           {0: (None, 16), 1: (None, 56)})

    def test_reject_unproved_adjustment(self):
        for f in ((1, 31, 31, 64, 0), (1, 31, 29, 80, 0), (1, 31, 31, 80, 1)):
            self.rows[2] = replace(self.rows[2], fields=f)
            with self.assertRaisesRegex(ValueError, "invalid split"):
                split_stack(self.rows, self.block, 160, 112)
        with self.assertRaisesRegex(ValueError, "intermediate SP"):
            split_stack(self.rows, replace(self.block, start=1), 160, 112)

    def test_mixed_load_order_and_live_scalar(self):
        self.rows[1] = Row(9, "ldrU", (1, 8, 21, 9), "next", (2,))
        self.rows[3] = Row(8, "ldp", (1, 0, 9, 21, 8), "next", (4,))
        reads = block_loads(self.rows, self.block)
        self.assertEqual([n for n, _ in reads], ["d_1", "lo_3", "hi_3"])
        self.assertIn("IsaWitness.Forms.Impl.Forms.LoadStore.", reads[0][1])
        self.assertEqual(reads[2][1], "BitVec 64")
        flag = Scalar("flag", 2, 64)
        self.assertEqual(scalar_argument(self.parent, flag, self.rows, 5, "out b"),
                         "((out b).g[2].extractLsb' 0 64)")
        self.rows[4] = Row(2, "movz", (1, 0, 1, 2), "next", (5,))
        self.assertIsNone(scalar_argument(self.parent, flag, self.rows, 5, "out b"))
