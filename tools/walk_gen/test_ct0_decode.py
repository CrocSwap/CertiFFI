# SPDX-License-Identifier: Apache-2.0
"""Tests for the CT0 decode span emitter."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen.ct0_decode import decode_ranges, render_decode
from walk_gen.encodings import Row
from walk_gen.render import EmitConfig, Span


class TestDecode(unittest.TestCase):
    cfg = EmitConfig("Test.Gen", "Test.Gen")
    span = Span("Example", "example", 3, 3, "ExampleText", "example", "")
    rows = (Row(0, "bl", (), "call", ()), Row(0, "addImm", (), "next", (2,)),
            Row(0, "ret", (), "ret", ()))

    def test_calls_and_return_included(self):
        src = render_decode(self.cfg, self.span, self.rows, "Test.Kernel")
        self.assertIn("CT0Decode.checked 0 3 mid operands", src)
        self.assertEqual(src.count("CT0Decode.checkedAt"), 1)
        self.assertIn("Word c (words i)", src)
        self.assertIn("CT0Decode.Evidence c listing i", src)
        self.assertIn("(span0_3_encoded j low high)", src)

    def test_self_loop(self):
        loop = self.rows[:2] + (Row(0, "condBranch", (), "branch", (1, 3)),)
        self.assertEqual(decode_ranges(loop, True), ((1, 3),))
        src = render_decode(self.cfg, self.span, loop, "Test.Kernel", loops_only=True,
                            labels=("Test.Labels", "Test.Labels.mid"))
        self.assertIn("public import Test.Labels", src)
        self.assertIn("CT0Decode.checked 1 3 Test.Labels.mid operands = true := by decide +kernel", src)
        self.assertIn("CT0Decode.checkedAt span1_3_ok", src)

    def test_no_silent_empty_certificate(self):
        with self.assertRaisesRegex(ValueError, "empty listing"):
            decode_ranges((), False)
        with self.assertRaisesRegex(ValueError, "no self-loop"):
            decode_ranges(self.rows, True)
        with self.assertRaisesRegex(ValueError, "size mismatch"):
            render_decode(self.cfg, self.span, self.rows[:-1], "Test.Kernel")
