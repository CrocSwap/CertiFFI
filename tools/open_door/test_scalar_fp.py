# SPDX-License-Identifier: Apache-2.0
"""Scalar FP steps for hand proofs. The ordinary walker still refuses these words."""
import tempfile
import unittest
from pathlib import Path

from . import listing, paths, vectors
from .test_shifted import RET, program


class ScalarFloat(unittest.TestCase):
    def test_steps(self):
        for word, asm, step, reads in [
            (0x9E620061, "scvtf d1, x3", "scvtfDFormula", {3}),
            (0x9E6203FF, "scvtf d31, xzr", "scvtfDFormula", set()),
            (0x1E624021, "fcvt s1, d1", "fcvtSFormula", set()),
            (0x1E3F2820, "fadd s0, s1, s31", "faddSFormula", set()),
            (0x1E623823, "fsub d3, d1, d2", "fsubDFormula", set()),
            (0x1E22C045, "fcvt d5, s2", "fcvtDFormula", set()),
            (0x1E601820, "fdiv d0, d1, d0", "fdivDFormula", set()),
            (0x1E630063, "ucvtf d3, w3", "ucvtfDFormula", {3}),
            (0x1E6303E1, "ucvtf d1, wzr", "ucvtfDFormula", set()),
            (0x1E620062, "scvtf d2, w3", "scvtfDFormula", {3}),
            (0x9E2200A4, "scvtf s4, x5", "scvtfSFormula", {5}),
            (0x1E2200E6, "scvtf s6, w7", "scvtfSFormula", {7}),
            (0x9E630230, "ucvtf d16, x17", "ucvtfDFormula", {17}),
            (0x9E230293, "ucvtf s19, x20", "ucvtfSFormula", {20}),
            (0x1E2302D5, "ucvtf s21, w22", "ucvtfSFormula", {22}),
            (0x1E602BFE, "fadd d30, d31, d0", "faddDFormula", set()),
            (0x1E223820, "fsub s0, s1, s2", "fsubSFormula", set()),
            (0x1E3018E6, "fdiv s6, s7, s16", "fdivSFormula", set()),
        ]:
            with self.subTest(asm=asm):
                rows, gaps = listing.rows_of("f", [word])
                self.assertFalse(gaps)
                row = paths.by_register(0, word)
                self.assertEqual(rows, [row])
                self.assertEqual(row.form + " " + ", ".join(vectors.registers(row)), asm)
                self.assertEqual(vectors.Entry.reads(row, None), reads)
                self.assertFalse(vectors.Entry.writes(row, None))
                self.assertEqual(vectors.operand(row), f".plain 0x{word:08x}#32")
                self.assertIn("SimdRecord." + step, vectors.step(0, row))
                self.assertIn("SimdArithmetic", vectors.imports(rows))
                self.assertIn(asm, listing.lean("f", 0x1000, [word], rows, "0" * 64))

    def test_sum(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program((0x9E620001, 0x1E624021, 0x1E202820, RET)))
            text = paths.write(elf, "f", [], folder)[1].read_text()
            self.assertIn("public import CertiFFI.Card.Entry.CallSafety.SimdArithmetic", text)
            self.assertIn("doubleOfInt (intSrc .doubleword x.core.g 0).toInt", text)
            self.assertIn("doubleToFloat (readDouble x.v 1)", text)
            self.assertIn("floatAdd (readFloat .single x.v 1) (readFloat .single x.v 0)", text)
            self.assertEqual(text.count("SimdRecord.atFp s x"), 3)

    def test_vector_source_keeps_its_step(self):
        row = paths.by_register(0, 0x5E61D820)
        self.assertIn("scvtfVecDFormula", vectors.step(0, row))
        self.assertEqual(vectors.registers(row), ["d0", "d1"])
        self.assertFalse(vectors.Entry.reads(row, None))

    def test_other_encodings(self):
        for word in [
            0x1EE03800,  # FSUB H0,H0,H0
            0x1EE2C000,  # FCVT D0,H0
            0x1EE01800,  # FDIV H0,H0,H0
            0x1EE30000,  # UCVTF H0,W0
            0x1E43FC00,  # UCVTF D0,W0,#1
            0x4EE0D400,  # FSUB V0.2D,V0.2D,V0.2D
            0x6E60FC00,  # FDIV V0.2D,V0.2D,V0.2D
            0x9E42FC00,  # SCVTF D0,X0,#1
            0x9EE20000,  # SCVTF H0,X0
            0x4E21D800,  # SCVTF V0.4S,V0.4S
            0x1E63C000,  # FCVT H0,D0
            0x1EE24000,  # FCVT S0,H0
            0x1EE02800,  # FADD H0,H0,H0
            0x4E20D400,  # FADD V0.4S,V0.4S,V0.4S
        ]:
            with self.subTest(word=hex(word)):
                self.assertIsNone(paths.by_register(0, word))
                rows, gaps = listing.rows_of("f", [word])
                self.assertEqual(rows, [None])
                self.assertEqual(gaps[0][:2], (0, "listing"))
                self.assertIn("the library has no name", gaps[0][2])
                with tempfile.TemporaryDirectory() as folder:
                    elf = Path(folder) / "p.elf"
                    elf.write_bytes(program((word, RET)))
                    with self.assertRaisesRegex(ValueError, "unsupported or ambiguous walker form"):
                        paths.write(elf, "f", [], folder)
