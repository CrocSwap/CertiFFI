# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .test_witnesses import symbol
from .write_witnesses import _locations, emit


class OutputTests(unittest.TestCase):
    def test_separate_pages(self):
        self.assertEqual(_locations([4092, 4096, 12288]), (8192, 16384, 20480))
        self.assertEqual(_locations([2**48 - 4]), (4096, 8192, 12288))

    def test_examples(self):
        for fill in (False, True):
            abi = SimpleNamespace(target=3, argument=0, length=6, constant=fill)
            text = emit(symbol("test", 4096), abi, "Pilot.Group", "A")
            self.assertIn("mappingFor sites " + ("8192" if fill else "12288") + " [2]", text)
            self.assertEqual(text.count("concrete_run _root_.A.test.certified"), 2)
            self.assertIn("outputEnv page sites stopPC 8192 0", text)
            self.assertIn("outputEnv page sites stopPC 8192 1", text)
            self.assertIn("setIfInBounds 3 8192", text)
            self.assertIn("setIfInBounds 6 1", text)
            self.assertIn("g[3] = ByteLoop.dest start", text)
            self.assertIn("StoreLoop.ByteOutput", text)
            self.assertIn("⟨1, 171⟩" if fill else "[7]", text)
            self.assertEqual("0 4779" in text, fill)
            self.assertEqual("readElement" in text, not fill)
            self.assertEqual(text.count("Mapping.outputWindow"), 1)
