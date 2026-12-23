# SPDX-License-Identifier: Apache-2.0
import unittest

from .local_read import reaching_fill
from .loop_skeleton import Unsupported
from .test_local_array import FIRST, LOAD, MASK, PAIR, STORE, loop
from .test_local_values import program


class ReachingFillTests(unittest.TestCase):
    def test_latest_fill(self):
        rows, _ = program(*loop(), *loop((*STORE[:-1], 2)), MASK, LOAD)
        self.assertEqual(reaching_fill(rows, 12).kind, "counter")

    def test_counted_read(self):
        rows, _ = program(*loop(), *loop(LOAD))
        self.assertEqual(reaching_fill(rows, 7).word, 2)

    def test_intervening_store(self):
        for ops in [(FIRST,), (MASK, STORE), (("cbz", 1, 2, 3), FIRST)]:
            rows, _ = program(*loop(), *ops, MASK, LOAD)
            with self.assertRaisesRegex(Unsupported, "overwrite"):
                reaching_fill(rows, 7 + len(ops))

    def test_two_fills_at_join(self):
        rows, _ = program(*loop(), ("cbz", 1, 6, 3), *loop(), MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "unique"):
            reaching_fill(rows, 13)

    def test_initialized_without_fill(self):
        rows, _ = program(PAIR, MASK, LOAD)
        with self.assertRaisesRegex(Unsupported, "overwrite"):
            reaching_fill(rows, 3)
