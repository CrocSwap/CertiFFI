# SPDX-License-Identifier: Apache-2.0
"""Exercise the plan alignment policy with synthetic decoder inputs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen.ct0_widths import width
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS


def row(tag, first=0):
    base, layout = next((base, layout) for name, base, _, layout in ALL_ENCODINGS
                        if name == tag)
    word = base | (first << layout[0][0] if layout else 0)
    if tag == "ldrReg":
        word |= 2 << 13  # UXTW, since option 000 is reserved
    if tag in ("ldrbPost", "strbPost"):
        word |= 1  # transfer register distinct from the base
    return decode("synthetic", 0, word, ALL_ENCODINGS, allow_dit_sys=True)


class TestWidths(unittest.TestCase):
    def check(self, decoded, default, *weaker):
        with self.subTest(tag=decoded.tag, fields=decoded.fields):
            self.assertEqual(width(decoded), default)
            for value in (default, *weaker):
                self.assertEqual(width(decoded, alignment=value), value)
            for bad in {0, 1, 2, 3, 4, 8, 16} - {default, *weaker}:
                with self.assertRaises(ValueError):
                    width(decoded, bad)
            for bad in (True, False, float(default), str(default), -1):
                with self.assertRaises(ValueError):
                    width(decoded, bad)

    def test_pair(self):
        self.check(row("ldp", 1), 8, 4, 1)
        self.check(row("ldp"), 8)
        self.check(row("stp", 1), 8)
        self.check(row("stp"), 4)
        for tag in ("ldpPost", "stpPre", "stpPost"):
            self.check(row(tag, 1), 8)
            with self.assertRaises(ValueError):
                width(row(tag))

    def test_scalar(self):
        for tag in ("ldrU", "ldrPost", "ldur"):
            self.check(row(tag), 4, 1)
            self.check(row(tag, 1), 8)
        for tag in ("strU", "strPost"):
            self.check(row(tag), 4)
            self.check(row(tag, 1), 8)

    def test_byte(self):
        for tag in ("ldrbU", "strbU", "ldrbPost", "strbPost"):
            self.check(row(tag, 1), 1)

    def test_no_data(self):
        for tag in ("bl", "ret", "condBranch", "cbz", "jump", "addImm", "rev"):
            self.check(row(tag), 8)

    def test_unsupported(self):
        for tag in ("ldrhU", "strhU", "ldrReg", "stur", "ldpPre", "sb"):
            with self.subTest(tag=tag):
                decoded = row(tag)
                with self.assertRaises(ValueError):
                    width(decoded, 8)


if __name__ == "__main__":
    unittest.main()
