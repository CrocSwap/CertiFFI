# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace
from types import SimpleNamespace

from .map_spec import Map, Operand
from .map_witnesses import emit, kinds
from .test_witnesses import symbol
from .witnesses import _locations


class ExampleTests(unittest.TestCase):
    def test_separate_pages(self):
        self.assertEqual(_locations([4092, 4096, 12288]), (8192, 16384, 20480))
        self.assertEqual(_locations([2**48 - 4]), (4096, 8192, 12288))

    def test_examples(self):
        fill = Map((Operand(0, "wo", 8, 3), Operand(1, "scalar", 8, 0)), 6, False, True)
        zip_ = Map((Operand(0, "rw", 32, 3), Operand(1, "ro", 32, 0), Operand(2, "ro", 32, 1, True)), 6, False, False)
        for abi in (fill, zip_):
            text = emit(symbol("test", 4096), SimpleNamespace(interface=abi), "Pilot.Group", "A")
            self.assertEqual(text.count("concrete_run _root_.A.test.certified"), len(kinds(abi)))
            for kind in kinds(abi):
                self.assertIn(f"namespace {kind}Case", text)
            self.assertIn("setIfInBounds 3 8192", text)
            self.assertIn("setIfInBounds 6 2", text)
            self.assertEqual("g[3] = MapLoop.dest start" in text, abi.returns)
            self.assertEqual("Or.inr rfl" in text, abi is zip_)
        self.assertEqual(kinds(fill), ("empty", "two"))
        self.assertEqual(kinds(zip_), ("empty", "two", "same"))
        # The declared bits are set, with other bits above them.
        text = emit(symbol("test", 4096), SimpleNamespace(interface=fill), "Pilot.Group", "A")
        self.assertIn("setIfInBounds 0 4779", text)
        end = replace(fill, end=True)
        self.assertIn("setIfInBounds 6 8194", emit(symbol("test", 4096), SimpleNamespace(interface=end), "P", "A"))


if __name__ == "__main__":
    unittest.main()
