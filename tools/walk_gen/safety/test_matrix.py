# SPDX-License-Identifier: Apache-2.0
"""Test the public command contract on synthetic declarations and probe logs."""
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from . import certification
from .compose import Gap
from .loop_paths import Path as Segment
from .matrix import author, check_probes, run_case


class MatrixTests(unittest.TestCase):
    def test_author(self):
        for array in (True, False):
            text = "layout Demo from image using AAPCS64\n"
            arg = "xs : roArray U @ x0 length x1" if array else "x : U @ x0"
            text += f"certify Demo.a ({arg}) returns x0 frame 0 keeps abi\n"
            if array:
                text += "  loop xs.prefix p => total p\n"
            text += "  models total\n"
            source, layout, name, arr = author(text, "Test", 1)
            self.assertEqual((layout, name, arr), ("Demo", "a", array))
            self.assertIn(text, source)
            self.assertEqual("scalarValue" in source, not array)
            self.assertEqual("by all_goals first | rfl | simp" in source, array)
            self.assertEqual("by all_goals simp" in source, not array)
            for lemma in ("mask_low", "low_sub", "low_or", "low_const"):
                self.assertEqual("CertiFFI.Card.Entry.CallSafety.Scalar." + lemma in source,
                                 not array)
            self.assertEqual("CertiFFI.Card.Walk.WordResult.low_widen" in source, not array)
            for term in ("Scalar.mask_low", "Scalar.shiftFactor", "BitVec.or_comm", "<;> grind only"):
                self.assertEqual(term in source, not array)
                self.assertNotIn(term, author(text+"  by rfl", "Test", 2)[0])
            with self.assertRaises(ValueError):
                author(text+"  by rfl", "Test", 1)
            with self.assertRaises(ValueError):
                author(text, "Test", 2)
            self.assertTrue(author(text+"  by rfl", "Test", 2)[0].endswith("by rfl"))

    def test_generation_gap_precedes_proof(self):
        path = Segment("skip", (0, 3, 4), ((0, 3),))
        gap = Gap(0, "cbz", "array fold", "unproved empty result", paths=(path,))
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            source = out / "Input.lean"
            source.write_text("layout Demo from image using AAPCS64\n"
                              "certify Demo.a (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                              "  loop xs.prefix p => total p\n  models total by rfl\n")
            report = {"sources": {}, "commands": {}}
            with patch.object(certification, "generate", side_effect=gap):
                run_case(out / "sample.elf", source, 2, out, "Test", out / "tmp", report)
        self.assertEqual(report["status"], "gap")
        self.assertEqual(report["stage"], "generate")
        self.assertEqual(report["commands"], {})
        self.assertIn("before checking the value proof", report["reason"])
        self.assertIn("skip path [0 → 3 → 4]", report["reason"])
        self.assertEqual(report["gap"]["paths"], [{"kind": "skip", "words": [0, 3, 4]}])

    def test_exact_probes(self):
        key = "Example.Concrete.demo.scalarCase.witnessed"
        text = f"'{key}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(check_probes(text, [key])[key], ["Classical.choice","Quot.sound","propext"])
        self.assertEqual(check_probes(f"'{key}' does not depend on any axioms", [key])[key], [])
        for log in ("", text*2, text.replace("propext", "sorryAx"),
                    text.replace("Example", "Unexpected"), text.replace("]", "")):
            with self.assertRaises(ValueError):
                check_probes(log, [key])
