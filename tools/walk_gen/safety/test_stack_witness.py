# SPDX-License-Identifier: Apache-2.0
import unittest

from .stack_witness import place


class StackTests(unittest.TestCase):
    def test_skip_text_input_and_return(self):
        stack = place([4096, 2**48 - 4], 8192, 12288, 16)
        self.assertEqual(stack.sp, 20480)
        self.assertIn("List.range' 4 1", stack.shared())
        self.assertIn("stackSeparated : 8192 + 8 ≤ 20464 ∨ 20480 ≤ 8192", stack.env(16))

    def test_multiple_pages_after_gap(self):
        stack = place([8192, 8 * 4096], 256, 16384, 4112)
        self.assertEqual(stack.sp, 28672)
        self.assertIn("List.range' 5 2", stack.shared())
        self.assertIn("mapping.outputOK 24560 4112", stack.shared())

    def test_exact_window_and_entry_sp(self):
        stack = place([8 * 4096], 0, 0x3000, 64)
        self.assertEqual(stack.sp, 8192)
        self.assertIn("mapping.outputOK 8128 64", stack.shared())
        for depth in (0, 16, 64):
            self.assertIn(f"outputEnv page sites stopPC {8192-depth} {depth}", stack.env(depth))
            self.assertNotIn("stackSeparated", stack.env(depth))
            self.assertIn(f"start.regs.SP_EL0 - BitVec.ofNat 64 {depth}", stack.grant(72, depth))
            self.assertIn(f"(start n).regs.SP_EL0 - BitVec.ofNat 64 {depth}",
                          stack.grant(72, depth, array=True))

    def test_byte_grant(self):
        stack = place([4096], 0, 16384, 16)
        for array, arg in [(False, ""), (True, " n")]:
            source = stack.grant(4096, 16, array=array)
            self.assertIn(f"Platform.Linked.byteBudget (d := args{arg})", source)
            self.assertIn(f"(stackByteGrant{arg}).toStackBudget", source)
            self.assertEqual(source.count("stackWritable"), 1)

    def test_bad_depths(self):
        for size in (-16, 0, 8, 2**48, 16.0):
            with self.assertRaises(ValueError):
                place([0], 256, 8192, size)
        stack = place([0], 256, 8192, 32)
        for depth in (-16, 8, 48, 16.0):
            with self.assertRaises(ValueError):
                stack.env(depth)
            with self.assertRaises(ValueError):
                stack.grant(0, depth)
