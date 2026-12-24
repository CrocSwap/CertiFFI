# SPDX-License-Identifier: Apache-2.0
import unittest

from .emit_block import BasicBlock
from .encodings import Row
from .function_binding import forwarded_scalar, pointer_proofs
from .function_spec import Buffer, FunctionSpec, Scalar


class BindingTests(unittest.TestCase):
    def setUp(self):
        self.parent = FunctionSpec("parent", (), 400, ())
        self.child = FunctionSpec("child", (Buffer("out", 0, 32, "w", 8),), 48, ("out",))
        self.rows = [Row(0, "bl", (1,), "call", (1, 1)),
                     Row(0, "addImm", (1, 0, 20, 32, 0), "next", (2,)),
                     Row(0, "strU", (1, 46, 31, 28), "next", (3,)),
                     Row(0, "bl", (1,), "call", (4, 4))]

    def emit(self, offset):
        return pointer_proofs(self.parent, self.child, self.rows, 3, 512,
                              BasicBlock(1, 1, 3, "fall"), {0: (None, offset)})

    def test_flag_across_child(self):
        flag = Scalar("flag", 2, 64)
        block = BasicBlock(1, 1, 3, "fall")
        self.rows[1] = Row(2, "orr", (1, 0, 19, 0, 31, 2), "next", (2,))
        param, proof = forwarded_scalar(self.rows, block, flag, "a.x2")
        self.assertIn("r.regs.gpr[19]", param)
        self.assertIn("mov_orr_val", proof)
        self.assertIn("exact savedScalar2", proof)
        self.assertNotIn("h.scalar", proof)
        self.rows[1] = Row(2, "movz", (1, 0, 0, 2), "next", (2,))
        with self.assertRaisesRegex(ValueError, "unsupported forwarded"):
            forwarded_scalar(self.rows, block, flag, "a.x2")
        param, proof = forwarded_scalar(self.rows, BasicBlock(0, 0, 0, "fall"), flag, "a.x2")
        self.assertEqual(param, "")
        self.assertIn("exact h.scalar2", proof)

    def test_low_word_forwarding(self):
        reg = Scalar("n", 2, 32)
        block = BasicBlock(1, 1, 3, "fall")
        self.rows[1] = Row(2, "orr", (0,0,20,0,31,2), "next", (2,))
        param, proof = forwarded_scalar(self.rows, block, reg, "a.x2")
        self.assertIn("gpr[20].extractLsb' 0 32", param)
        self.assertIn("WordResult.mov", proof)
        with self.assertRaisesRegex(ValueError, "unsupported forwarded"):
            forwarded_scalar(self.rows, block, Scalar("n", 2, 64), "a.x2")

    def test_stack_low_bit(self):
        self.rows[1] = Row(8, "addImm", (1,8,31,4,0), "next", (2,))
        self.rows[2] = Row(0, "orrImm", (1,1,0,0,8,0), "next", (3,))
        _, proof, _ = self.emit(117)
        self.assertIn("BitVec.add_eq_or_of_and_eq_zero", proof)
        self.assertIn("h.frame.aligned", proof)
        self.rows[1] = Row(8, "addImm", (1,8,31,5,0), "next", (2,))
        with self.assertRaisesRegex(ValueError, "even displacement"):
            self.emit(117)

    def test_saved_base(self):
        params, proof, args = self.emit(240)
        self.assertIn("r.regs.gpr[20] = a.stack + 208#64", params)
        self.assertIn("addImm_gpr_val", proof)
        self.assertIn("live20", proof)
        self.assertNotIn("b1_g_3", proof)
        self.assertEqual(args, ["x0"])

    def test_stack_base(self):
        self.rows[1] = Row(0, "addImm", (1, 0, 31, 5, 0), "next", (2,))
        params, proof, _ = self.emit(117)
        self.assertEqual(params, "")
        self.assertIn("addImm_sp_val", proof)
        self.assertIn("p + 5#64", proof)
        with self.assertRaisesRegex(ValueError, "incorrect stack origin"):
            self.emit(118)

    def test_saved_base_subtraction(self):
        self.rows[1] = Row(0, "subImm", (1, 0, 29, 32, 0), "next", (2,))
        params, proof, _ = self.emit(176)
        self.assertIn("r.regs.gpr[29] = a.stack + 208#64", params)
        self.assertIn("subImm_gpr_val", proof)
        self.assertIn("p - 32#64", proof)
        self.assertIn("BitVec.sub_eq_add_neg", proof)

    def test_reject_lost_origin(self):
        self.rows[1] = Row(0, "movz", (1, 0, 12, 0), "next", (2,))
        with self.assertRaisesRegex(ValueError, "unsupported pointer definition"):
            self.emit(240)

    def test_forwarded_constant_has_no_register(self):
        from dataclasses import replace
        buf = Buffer("constants", None, 16, "r", 8, base="data", rodata_offset="8")
        child = replace(self.child, buffers=(buf,), result=("x0",))
        parent = replace(self.parent, buffers=(buf,))
        args = (child, self.rows, 3, 512, BasicBlock(1, 1, 3, "fall"), {})
        self.assertEqual(pointer_proofs(parent, *args), ("", "\n", []))
        with self.assertRaisesRegex(ValueError, "global not forwarded"):
            pointer_proofs(self.parent, *args)

    def test_stride_is_part_of_live_equation(self):
        from dataclasses import replace
        from .function_spec import Loop
        buf = Buffer("table", None, 384, "r", 8, base="data", rodata_offset="64")
        parent = replace(self.parent, buffers=(buf,), loops=(Loop(1, 8, "inv"),))
        child = FunctionSpec("child", (Buffer("arg", 0, 32, "r", 8),), 0, ("x0",))
        self.rows[1] = Row(0, "orr", (1, 0, 20, 0, 31, 0), "next", (2,))
        self.rows.extend([Row(20, "addImm", (1, 20, 20, 48, 0), "next", (5,)),
                          Row(0, "condBranch", (), "branch", (1, 6))])
        params, proof, args = pointer_proofs(parent, child, self.rows, 3, 512,
            BasicBlock(1, 1, 3, "fall"), {0: ("table", 0), 20: ("table", 0)})
        self.assertIn("r.regs.gpr[20] = (Load.layout.rodataBase + BitVec.ofNat 64 (64))", params)
        self.assertIn("BitVec.ofNat 64 (0 + 48 * idx0)", proof)
        self.assertNotIn("a.ptable", params)
        self.assertEqual(args, ["x0", "fit0"])

    def test_indexed_ready_from_live_header(self):
        from dataclasses import replace
        from .function_binding import indexed_ready
        from .function_schedule import Schedule
        from .function_spec import Loop
        buf = Buffer("table", None, 384, "r", 8, base="data", rodata_offset="64")
        parent = replace(self.parent, buffers=(buf,), loops=(Loop(2, 8, "inv"),))
        parent = Schedule(parent, 448, ((3,"child"),), (BasicBlock(1,2,3,"fall"),), (6,))
        child = Schedule(self.child, 48, (), (), (1,))
        rows = [Row(20, "adrp", (0,20), "next", (1,)),
                Row(20, "addImm", (1,20,20,64,0), "next", (2,)),
                Row(0, "orr", (1,0,20,0,31,0), "next", (3,)),
                Row(0, "bl", (9,), "call", (4,4)),
                Row(20, "addImm", (1,20,20,48,0), "next", (5,)),
                Row(0, "condBranch", (), "branch", (2,6))]
        text = indexed_ready(parent, child, rows, 3)
        for token in ("fromLoop_3", "i < 8", "EC.gprAt r 20", "48 * i", "block1_out",
                      "blockBind_3", "SP_EL0 - 400#64", "BlPost u v 9#26"):
            self.assertIn(token, text)
        with self.assertRaisesRegex(ValueError, "indexed loop"):
            indexed_ready(parent, child, rows[:-1], 3)
