# SPDX-License-Identifier: Apache-2.0
"""Writeback is a base update, not the contents of a load."""
import unittest

from ..emit_block import render_blocks
from ..render import EmitConfig, Span
from .equations import projections
from .test_transfer import listing
from .transfer import trace


def project(*ops):
    rows = listing(*ops, 0xd65f03c0)
    captured = {}
    n = len(rows)
    render_blocks(EmitConfig("Test.Gen", "Test.Gen"),
                  Span("Writeback", "writeback", n, n, "T", "t", ""),
                  0, rows, snapshot_steps=captured)
    return projections(rows, trace(rows), captured[0])


class WritebackTest(unittest.TestCase):
    def test_pair(self):
        eq = project(0xa9bf7bfd, 0xa8c17bfd)
        self.assertEqual(eq.local(1, 31), f"(sp + {2**64 - 16}#64)")
        self.assertEqual(eq.local(2, 31), f"((sp + {2**64 - 16}#64) + 16#64)")
        with self.assertRaises(ValueError):
            eq.local(2, 30)

    def test_post_index_gpr(self):
        eq = project(0xf8408462)
        self.assertEqual(eq.local(1, 3), "(g[3] + 8#64)")
        with self.assertRaises(ValueError):
            eq.local(1, 2)

    def test_independent_adds(self):
        eq = project(0x910183e0, 0x910183e1, 0x910103e2)
        untouched = eq.local_eq(3, 28)
        self.assertIn("Vector.getElem_setIfInBounds_ne", untouched)
        self.assertNotIn("addSubImmU_val64", untouched)
        self.assertNotIn("Vector.getElem_setIfInBounds_ne", eq.local_eq(3, 2))
        self.assertEqual(eq.reg(3, 28, 28), untouched)

    def test_stack_store_after_gpr_changes(self):
        eq = project(0xd10383ff, 0x910183e0, 0x910183e1, 0x910103e2, 0xa90c7bfd)
        term = eq.address(4)
        actual, proof = term.split(" from rfl) ", 1)
        self.assertIn("baseOf (b0_g_4", actual)
        self.assertIn("+ 192#64", actual)
        self.assertIn("sp + BitVec.ofInt 64 (-32)", proof)
        self.assertNotIn("baseOf (b0_g_4", proof)
        other = project(0x910183e0, 0xa9010c22)
        self.assertNotIn("Eq.trans", other.address(1))

    def test_stack_offset_zero_and_post_index(self):
        eq = project(0x910183e0, 0xa90027e8, 0xa8c17bfd)
        self.assertIn("+ 0#64) from rfl", eq.address(1))
        self.assertNotIn("Eq.trans", eq.address(2))

    def test_buffer_offset_uses_unchanged_register(self):
        eq = project(0x910183e0, 0xa9010c22)
        self.assertIn("congrArg", eq.address(1))
        updated = project(0x910183e1, 0xa9010c22)
        self.assertNotIn("congrArg", updated.address(1))

    def test_skip_pair_before_single_write(self):
        eq = project(0xaa0003f3, 0x910083fd, 0xa9402808)
        term = eq.local_eq(3, 19)
        self.assertEqual(term.count("Vector.getElem_setIfInBounds_ne"), 3)
        self.assertIn("Transfer.copyX", term)
