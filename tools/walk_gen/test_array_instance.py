# SPDX-License-Identifier: Apache-2.0
import unittest

from .safety.array_instance import emit_binding
from .safety.array_shape import LoopShape, recognize
from .test_array_shape import fold, listing


class BindingTests(unittest.TestCase):
    def test_incoming_cursor(self):
        rows = listing(*fold()[1:])
        shape, = recognize(rows)
        self.assertIsInstance(shape, LoopShape)
        self.assertIsNone(shape.cursor_init)
        with self.assertRaisesRegex(ValueError, "explicit cursor copy"):
            emit_binding(rows, shape, listing="text")

    def test_copy_width(self):
        for width in (0, 1):
            ops = fold()
            ops[1:2] = [("movz", 1, 2, 1, 12), ("orr", width, 0, 12, 0, 31, 7)]
            rows = listing(*ops)
            shape, = recognize(rows)
            self.assertEqual(shape.zero, 0 if width == 0 else 1 << 32)
            with self.assertRaises(ValueError):
                emit_binding(rows, shape, listing="text")
