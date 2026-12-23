# SPDX-License-Identifier: Apache-2.0
"""The stored value comes from the actual STR, never from the array declaration."""
from dataclasses import FrozenInstanceError, replace
import unittest

from ..compose_cases import listing
from .compose import ENCODINGS
from .local_values import FillValue, fill_value
from .loop_skeleton import Unsupported
from .test_local_array import ALLOC, FIRST, LOAD, MASK, PAIR, POP, RET, STORE, loop, plan


def program(*body):
    return listing(ALLOC, *body, POP, RET, encodings=ENCODINGS), plan(*body)


class LocalValueTests(unittest.TestCase):
    def test_fill_read(self):
        rows, p = program(*loop(), MASK, LOAD)
        source = fill_value(rows, p, 2)
        self.assertEqual(source, FillValue(2, 2, 1, 2, "invariant"))
        self.assertEqual(source.render("acc + 3#64"), "(fun _ => acc + 3#64)")
        with self.assertRaises(FrozenInstanceError):
            source.count = 7
        for missing in (None, "", " "):
            with self.assertRaisesRegex(Unsupported, "loop-entry"):
                source.render(missing)

    def test_store_operand(self):
        # Changing just Rt leaves the layout unchanged.
        _, p = program(*loop())
        for reg, kind, term in ((2, "counter", "(BitVec.ofNat 64)"),
                                (31, "zero", "(fun _ => 0#64)"),
                                (9, "invariant", "(fun _ => v9)")):
            rows, _ = program(*loop((*STORE[:-1], reg)))
            source = fill_value(rows, p, 2)
            self.assertEqual(source, FillValue(2, 2, reg, 2, kind))
            self.assertEqual(source.render("v9" if reg == 9 else None), term)

    def test_count_and_position(self):
        rows, p = program(FIRST, *loop(n=1))
        self.assertEqual(fill_value(rows, p, 3), FillValue(3, 2, 1, 1, "invariant"))

    def test_not_fills(self):
        for body, i in (((MASK, STORE), 2), ((PAIR, *loop(LOAD)), 3), ((FIRST,), 1),
                        (loop(), 0)):
            rows, p = program(*body)
            with self.assertRaisesRegex(Unsupported, "counted local store"):
                fill_value(rows, p, i)

    def test_stale_plan(self):
        rows, p = program(*loop())
        _, shorter = program(*loop(n=1))
        for bad in (shorter, replace(p, before={})):
            with self.assertRaisesRegex(Unsupported, "disagrees"):
                fill_value(rows, bad, 2)
