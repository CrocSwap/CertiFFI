# SPDX-License-Identifier: Apache-2.0
"""Exercise model extraction independently of symbol names or image placement."""
from dataclasses import replace
import unittest
from unittest.mock import patch

from . import scalar_path
from .compose import Gap, compose
from .scalar import emit, operation, reduction
from .test_transfer import listing
from .typed_spec import Interface


def render(*words, src=0, dst=0):
    rows = listing(*words, 0xd65f03c0)
    return emit(rows, Interface(src, dst), compose(rows, inputs={src: "x"}))


def render_args(regs, *words, dst=0):
    abi = Interface(regs[0], dst, extra_inputs=regs[1:])
    rows = listing(*words, 0xd65f03c0)
    return emit(rows, abi, compose(rows, inputs=abi.scalar_inputs))


class ScalarTest(unittest.TestCase):
    def test_declared_order_and_exact_result(self):
        # SUB X0, X2, X0 reads both initial values before overwriting X0.
        text = render_args((2, 0), 0xcb000040)
        self.assertIn("def scalarValue (x0 x1 : BitVec 64)", text)
        self.assertIn("let v0 : BitVec 64 := x0 - x1", text)
        self.assertIn("(shape : Certify.MultiShape) (f : BitVec 64 → BitVec 64 → BitVec 64)", text)
        self.assertIn("∀ x0 x1, scalarValue x0 x1 = f x0 x1", text)
        self.assertIn("let x0 := s.regs.gpr[2]", text)
        self.assertIn("let x1 := s.regs.gpr[0]", text)
        self.assertIn("answer.trans (value x0 x1)", text)
        self.assertIn("s.regs.gpr.setIfInBounds 0 (f x0 x1)", text)
        self.assertIn("apply Vector.ext", text)
        swapped = render_args((0, 2), 0xcb000040)
        self.assertIn("let v0 : BitVec 64 := x1 - x0", swapped)

    def test_multiple_reaching_inputs(self):
        # Update X2, then read the original X7 and the new X2.
        text = render_args((2, 7), 0x91000442, 0xcb0200e0)
        self.assertIn("x0 + 1#64", text)
        self.assertIn("x1 - v0", text)
        self.assertIn("write0, Vector.getElem_setIfInBounds_ne, x1", text)
        self.assertIn("Done s (f x0 x1) dst", text)
        self.assertNotIn("apply Vector.ext", text)

    def test_unused_arguments_stay_in_abi(self):
        text = render_args((3, 0, 6), 0x91000463)
        self.assertIn("def scalarValue (_x0 x1 _x2 : BitVec 64)", text)
        self.assertNotIn("let v0", text.split("theorem prove")[0])
        self.assertIn("have write0", text)
        self.assertIn("write0, Vector.getElem_setIfInBounds_ne, x1", text)
        self.assertIn("Done s (f x0 x1 x2) dst", text)
        constant = render_args((7, 0), 0xd2800000)
        self.assertIn("def scalarValue (_x0 _x1 : BitVec 64)", constant)

    def test_all_scalar_argument_counts(self):
        for arity in range(2, 9):
            with self.subTest(arity=arity):
                regs = tuple(reversed(range(arity)))
                words = [0x8b000000 | (r << 16) for r in range(1, arity)]
                text = render_args(regs, *words)
                args = " ".join(f"x{i}" for i in range(arity))
                self.assertIn(f"def scalarValue ({args} : BitVec 64)", text)
                self.assertIn(f"∀ {args}, scalarValue {args} = f {args}", text)
                self.assertEqual(text.count("have write"), arity - 1)
                for i, reg in enumerate(regs):
                    self.assertIn(f"let x{i} := s.regs.gpr[{reg}]", text)

    def test_mixed_width_preserves_arbitrary_upper_bits(self):
        rows = listing(0xcb000040, 0xd65f03c0)
        abi = Interface(2, 0, extra_inputs=(0,), input_bits=(8, 16), result_bits=32)
        text = emit(rows, abi, compose(rows, inputs=abi.scalar_inputs))
        self.assertIn("def scalarValue (x0 x1 : BitVec 64)", text)
        self.assertIn("∀ x0 x1, ((scalarValue x0 x1).extractLsb' 0 32) = "
                      "f ((x0).extractLsb' 0 8) ((x1).extractLsb' 0 16)", text)
        self.assertIn("congrArg (fun z : BitVec 64 => z.extractLsb' 0 32) answer", text)
        self.assertNotIn("apply Vector.ext", text)
        wide = emit(rows, replace(abi, result_bits=64), compose(rows, inputs=abi.scalar_inputs))
        self.assertIn("∀ x0 x1, scalarValue x0 x1 = f ((x0).extractLsb' 0 8)", wide)
        self.assertIn("apply Vector.ext", wide)

    def test_multi_input_mismatch(self):
        rows = listing(0xcb000040, 0xd65f03c0)
        program = compose(rows, inputs={2: "x0", 0: "x1"})
        with self.assertRaisesRegex(ValueError, "stale"):
            emit(rows, Interface(0, 0, extra_inputs=(2,)), program)
        with self.assertRaisesRegex(Gap, "unbound"):
            render_args((0, 1), 0xcb000040)
        with self.assertRaisesRegex(Gap, "result"):
            render_args((0, 2), 0xcb000040, dst=7)
        for regs in ((0, 0), (0, 8), (8, 0), tuple(range(9))):
            with self.subTest(regs=regs), self.assertRaises(ValueError):
                render_args(regs, 0x91000400)

    def test_snapshot_arguments(self):
        row, = listing(0x91001461)
        expr, lemma = operation(7, row, "t.g", {3: "acc"}, pc="here", sp="t.sp")
        self.assertEqual(expr, "acc + 5#64")
        self.assertEqual(lemma, "Transfer.addImm t.g here t.sp 1 3 5 (by decide)")

    def test_binding(self):
        a, b = render(0x91000400), render(0x91002400)
        self.assertEqual(a.replace("1#64", "9#64").replace(" 1 (by decide)", " 9 (by decide)"), b)
        self.assertIn("x + 1#64", a)
        self.assertIn("path0.body", a)
        self.assertIn("Finish.atRet (i := 1)", a)
        self.assertNotIn("namespace path0", a)
        self.assertIn("apply Vector.ext", a)

    def test_forwarding_and_overwrite(self):
        # Copy the input, update another register twice, then use both reaching values.
        text = render(0xaa0003e3, 0x91001461, 0xd1000c22, 0xca030042, 0x8b010040)
        for expr in ("v0 + 5#64", "v1 - 3#64", "v2 ^^^ v0", "v3 + v1", "Finish.atRet (i := 5)"):
            self.assertIn(expr, text)
        self.assertNotIn("apply Vector.ext", text)
        self.assertEqual(text.count("have write"), 5)

    def test_source_survives_other_writes(self):
        text = render(0x91000410, 0x91000411)
        self.assertNotIn("let v", text.split("theorem prove")[0])
        self.assertEqual(text.count("have write"), 2)
        self.assertIn("have answer : (path0.after1 img (initial s)).g[0] = x", text)
        self.assertIn("write1, write0, Vector.getElem_setIfInBounds_ne", text)

    def test_alias_operands(self):
        text = render(0x8b000000, 0x8a200000)
        self.assertIn("x + x", text)
        self.assertIn("v0 &&& ~~~ v0", text)
        self.assertEqual(text.count("have arg"), 2)

    def test_role_change(self):
        text = render(0x91001461, src=3, dst=1)
        self.assertIn("let x := s.regs.gpr[3]", text)
        self.assertIn(".g[1] = f x", text)
        with self.assertRaisesRegex(Gap, "unbound"):
            render(0x91001461)
        with self.assertRaisesRegex(Gap, "result"):
            render(0x91001461, src=3)

    def test_repeated_destination(self):
        text = render(0x91000400, 0xd1000400)
        self.assertIn("v0 - 1#64", text)
        self.assertIn("apply Vector.ext", text)
        self.assertIn("Finish.atRet (i := 2)", text)

    def test_w_and_x_zero(self):
        for word in (0x52800000, 0x2a1f03e0, 0xd2800000, 0xaa1f03e0):
            with self.subTest(word=hex(word)):
                text = render(word)
                self.assertIn("def scalarValue (_x", text)
                self.assertIn("let v0 : BitVec 64 := 0#64", text)

    def test_operand_order(self):
        values = {1: "a", 2: "b", 3: "c"}
        for word, expected in ((0x8b020020, "a + b"), (0xca020020, "a ^^^ b"),
                               (0x8a020020, "a &&& b"), (0xaa020020, "a ||| b"),
                               (0x8b020c20, "a + (b <<< (3 : Nat))"),
                               (0xcb020020, "a - b"), (0xcb020420, "a - (b <<< (1 : Nat))"),
                               (0x9b027c20, "a * b"), (0x9b020c20, "c + a * b")):
            with self.subTest(word=hex(word)):
                row, = listing(word)
                self.assertEqual(operation(4, row, "state.g", values)[0], expected)

    def test_immediates_and_shifts(self):
        for word, expected in (
                (0x528006a0, "53#64"), (0xd28006a0, "53#64"),
                (0x92402c20, "a &&& 4095#64"), (0xd27b0020, "a ^^^ 32#64"),
                (0x321c03e0, "BitVec.setWidth 64 (0#32 ||| 16#32)"),
                (0xca422420, "a ^^^ (b >>> (9 : Nat))"),
                (0x8b400400, "x + (x >>> (1 : Nat))"),
                (0x8a000400, "x &&& (x <<< (1 : Nat))"),
                (0x0b000000, "BitVec.setWidth 64 ((BitVec.setWidth 32 x) + (BitVec.setWidth 32 x))")):
            with self.subTest(word=hex(word)):
                row, = listing(word)
                expr, _ = operation(4, row, "state.g", {0: "x", 1: "a", 2: "b"})
                self.assertEqual(expr, expected)

    def test_signed_pc_offsets(self):
        for word, expected in (
                (0x10000043, "here + 8#64"),
                (0xf0ffffe3, f"(Sail.BitVec.updateSubrange here 11 0 0#12) + {(1 << 64) - 4096}#64")):
            row, = listing(word)
            self.assertEqual(operation(0, row, "g", {}, pc="here")[0], expected)
            with self.assertRaises(ValueError):
                render(word, dst=3)

    def test_multiply_widths(self):
        for word, expected in (
                (0x1b007c00, "BitVec.setWidth 64"),
                (0x9b028c20, "(BitVec.toNat c : Int) - (BitVec.toNat a : Int) * (BitVec.toNat b : Int)"),
                (0x9b220c20, "(BitVec.toInt (BitVec.setWidth 32 a))"),
                (0x9ba20c20, "(BitVec.toNat (BitVec.setWidth 32 b) : Int)"),
                (0x9bc27c20, "127 64")):
            with self.subTest(word=hex(word)):
                row, = listing(word)
                expr, _ = operation(0, row, "g", {0: "x", 1: "a", 2: "b", 3: "c"})
                self.assertIn(expected, expr)

    def test_extended_sp(self):
        row, = listing(0x8b22cbe3)
        expr, _ = operation(0, row, "g", {2: "b"}, sp="base")
        self.assertEqual(expr, "base + ((BitVec.signExtend 64 (BitVec.setWidth 32 b)) <<< (2 : Nat))")
        with self.assertRaises(ValueError):
            render(0x8b22cbe3, src=2, dst=3)

    def test_reject_stale_path(self):
        rows = listing(0x91000400, 0xd65f03c0)
        p = compose(rows, inputs={0: "x"})
        for bad in (replace(p, paths=()), replace(p, inputs={1: "x"}),
                    replace(p, returns=(0,)), replace(p, writes=frozenset())):
            with self.assertRaisesRegex(ValueError, "stale"):
                emit(rows, Interface(0, 0), bad)
        with self.assertRaisesRegex(ValueError, "stale"):
            emit(listing(0x91002400, 0xd65f03c0), Interface(0, 0), p)

    def test_reject_out_of_scope(self):
        for word in (0x9100041e, 0x91000412, 0x9100041f, 0xf9400000,
                     0x910007c0, 0x910007e0, 0xd65f03c0):
            with self.subTest(word=hex(word)), self.assertRaises(ValueError):
                render(word)

    def test_conditional_shared_return(self):
        # CMP, B.GT, ADD, RET, SUB, B back to RET.
        rows = listing(0xf100001f, 0x5400006c, 0x91000400, 0xd65f03c0,
                       0xd1000400, 0x17fffffe)
        abi = Interface(0, 0)
        cost, proof = reduction(rows, abi, compose(rows, inputs=abi.scalar_inputs))
        self.assertIn("decide ((0#64).toInt < x.toInt)", cost.prelude)
        self.assertEqual(cost.expr, "if branchTaken s.regs.gpr[0] then 5 else 4")
        self.assertEqual(proof.count("Finish.atRet (i := 3)"), 2)
        self.assertIn("cases edge : branchTaken x with", proof)
        self.assertIn("as_aux_lemma =>", proof)
        self.assertIn("fun (baseRegs : Vector (BitVec 64) 31)", proof)
        self.assertIn("path0.after5", proof)
        self.assertIn("path1.after2", proof)
        self.assertEqual(proof.count("apply Vector.ext"), 2)

    def test_conditional_distinct_returns(self):
        # Intervening NOP preserves the comparison. One arm returns the input.
        rows = listing(0xf100001f, 0xd503201f, 0x54000061, 0x91000400,
                       0xd65f03c0, 0xd65f03c0)
        abi = Interface(0, 0, input_bits=(32,), result_bits=32)
        cost, proof = reduction(rows, abi, compose(rows, inputs=abi.scalar_inputs))
        self.assertIn("decide (x ≠ 0#64)", cost.prelude)
        self.assertIn("then 4 else 5", cost.expr)
        self.assertIn("Finish.atRet (i := 4)", proof)
        self.assertIn("Finish.atRet (i := 5)", proof)
        self.assertEqual(proof.count("= f0 := flags0"), 2)
        self.assertIn("extractLsb' 0 32", proof)

    def test_branch_requires_reaching_flags(self):
        with self.assertRaisesRegex(Gap, "NZCV"):
            render(0x54000040, 0x91000400)

    def test_nested_conditions_unsupported(self):
        with self.assertRaises(ValueError):
            render(0xf100001f, 0x54000060, 0x54000041, 0x91000400)

    def test_constant_built_in_halves(self):
        # MOVZ W1, #0x86a0; MOVK W1, #1, LSL 16; ADD X0, X0, X1
        with patch.object(scalar_path, "covers", return_value=False):
            text = render(0x5290d401, 0x72a00021, 0x8b010000)
        self.assertIn("let v2 : BitVec 64 := x + 100000#64", text)
        self.assertIn("setIfInBounds 1 100000#64", text)
        self.assertIn("by decide +kernel", text)
