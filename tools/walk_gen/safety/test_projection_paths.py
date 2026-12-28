# SPDX-License-Identifier: Apache-2.0
"""Local register equations across copies and opaque register writes."""
import unittest

from .test_equation_writeback import project


class ProjectionPaths(unittest.TestCase):
    def test_copy_across_unrelated_result(self):
        p = project(0xaa0103e3, 0xca020000)
        self.assertEqual(p.local(2, 3), "g[1]")
        self.assertIn("Transfer.copyX", p.reg(2, 1, 3))
        self.assertIn("Vector.getElem_setIfInBounds_ne", p.local_eq(2, 3))
        with self.assertRaises(ValueError):
            p.local(2, 0)

    def test_add_from_stack(self):
        p = project(0x910043e2, 0xca020000)
        self.assertEqual(p.local(2, 2), "(sp + 16#64)")
        self.assertIn("Transfer.addSP", p.local_eq(2, 2))

    def test_page(self):
        p = project(0x90000004, 0x91004084, 0xaa0103e3)
        eq = p.page(3, 4, "layout", "address")
        self.assertIn("(layout).finish", eq)
        self.assertIn("(layout).machine", eq)
        for word, reg in [(1, 4), (3, 3), (3, 31)]:
            with self.assertRaises(ValueError):
                p.page(word, reg, "layout", "address")
        stale = project(0x90000004, 0x91004084, 0xaa0103e4)
        with self.assertRaises(ValueError):
            stale.page(3, 4, "layout", "address")

    def test_zero_extended_move(self):
        p = project(0x12800001)
        self.assertEqual(p.local(1, 1), "4294967295#64")
        self.assertEqual(p.local_eq(1, 1), p.immediate(1, 1, 64))

    def test_low_word_copy(self):
        p = project(0x2a0103e3)
        self.assertIn("Walk.copyW", p.copy32(1, 3, 1))
        for args in [(1, 3, 2), (1, 1, 3), (0, 3, 1), (1, 31, 1)]:
            with self.assertRaises(ValueError):
                p.copy32(*args)
        with self.assertRaises(ValueError):
            project(0xaa0103e3).copy32(1, 3, 1)

    def test_copy_across_paired_load(self):
        p = project(0xaa0103e3, 0xa8c17bfd)
        text = p.local_eq(2, 3)
        self.assertIn("simp (disch := decide +kernel) only", text)
        self.assertIn("Transfer.copyX", text)

    def test_copied_constant(self):
        for first, move, dst, value in ((0x52800041, 0xaa0103e2, 2, 2),
                                        (0x12800001, 0xaa0103e3, 3, 4294967295)):
            p = project(first, move)
            self.assertEqual(p.local(2, dst), f"{value}#64")
            term = p.local_eq(2, dst)
            self.assertIn("Transfer.copyX", term)
            self.assertIn(f"= {value}#64", term)

    def test_copied_before_overwrite(self):
        p = project(0x52800041, 0xaa0103e2, 0x52800061, 0xaa0203e3)
        self.assertEqual(p.local(4, 3), "2#64")
        self.assertEqual(p.local(4, 1), "3#64")
        self.assertEqual(p.local_eq(4, 3).count("Transfer.copyX"), 2)
        with self.assertRaises(ValueError):
            project(0x52800041, 0xca020021, 0xaa0103e2).local_eq(3, 2)

    def test_offset_after_stack_adjustment(self):
        p = project(0xd10083ff, 0x910023e2, 0xaa0303e4)
        term = p.arg(3, 2)
        self.assertIn("Transfer.addSP", term)
        self.assertIn("sp + BitVec.ofInt 64 (-24)", term)
        self.assertIn("Vector.getElem_setIfInBounds_ne", term)

    def test_copied_arguments_across_unrelated_add(self):
        p = project(0xaa0003f4, 0x91010020, 0xaa0103f3)
        for dst, src in ((19, 1), (20, 0)):
            term = p.arg(3, dst)
            self.assertIn(f"= g[{src}] + BitVec.ofInt 64 (0)", term)
            self.assertIn("Transfer.copyX _", term)
            self.assertIn("Vector.getElem_setIfInBounds_ne", term)

    def test_frame_pointer_sub_through_copy(self):
        p = project(0xd107c3ff, 0x9106c3fd, 0xaa0003e1, 0xd10083a0, 0xaa0203f4)
        term = p.arg(5, 0)
        self.assertIn("IsaWitness.Release.Export.KitL1.addSubImmU_val64 true", term)
        self.assertIn("Transfer.addSP", term)
        self.assertIn("sp + BitVec.ofInt 64 (-96)", term)

    def test_immediate_across_unrelated_writes(self):
        p = project(0x52800036, 0xaa0003f3, 0x910143fd)
        term = p.immediate(3, 22, 64)
        self.assertEqual(term.count("Vector.getElem_setIfInBounds_ne"), 2)
        self.assertIn("Vector.getElem_setIfInBounds_self", term)
        self.assertIn("= 1#64", term)

    def test_offset_after_copy(self):
        p = project(0xaa0103e3, 0x91008062)
        term = p.arg(2, 2)
        self.assertIn("Transfer.addImm", term)
        self.assertIn("Transfer.copyX", term)
        self.assertIn("g[1] + BitVec.ofInt 64 (32)", term)
        self.assertNotIn("Transfer.addSP", term)
        with self.assertRaises(ValueError):
            project(0xaa0103e3, 0x91008062, 0xca020022).arg(3, 2)
