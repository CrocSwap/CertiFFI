# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace

from .safety.array_machine import emit_entry, emit_iteration
from .test_array_shape import fold, listing, recognize


class MachineEmission(unittest.TestCase):
    def test_register_roles(self):
        for base, cur, count, elem, acc in [(0, 3, 1, 2, 0), (6, 9, 5, 8, 7), (3, 1, 2, 0, 3)]:
            rows = listing(*fold(base, cur, count, elem, acc))
            shape, = recognize(rows)
            entry = emit_entry(rows, shape, preserve_from=10)
            body = emit_iteration(rows, shape, preserve_from=10)
            self.assertIn(f"setIfInBounds {cur} s.regs.gpr[{base}]", entry)
            self.assertIn(f"Loop.zero64 _ {count} ", entry)
            self.assertIn(f"Transfer.loadAdd g {elem} {cur} {acc} {acc}", body)
            self.assertIn(f"change g2[{count}].toNat", body)
            self.assertIn("Loop.latch", body)

    def test_reject_wrong_binding(self):
        rows = listing(*fold())
        shape, = recognize(rows)
        for fn in (emit_entry, emit_iteration):
            for wrong in (replace(shape, cursor=10), replace(shape, accumulator=10)):
                with self.assertRaisesRegex(ValueError, "does not match"):
                    fn(rows, wrong, preserve_from=12)
            with self.assertRaisesRegex(ValueError, "preserved register"):
                fn(rows, shape, preserve_from=9)
