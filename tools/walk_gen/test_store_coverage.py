# SPDX-License-Identifier: Apache-2.0
"""Fail closed on an unproved memory width, cursor or offset."""
import unittest
from types import SimpleNamespace

from .encodings import Row
from .store_coverage import _grant


class StoreCoverageTests(unittest.TestCase):
    def test_byte_write(self):
        r = Row(0, "strbPost", (1, 11, 12), "next", (1,))
        _, grants = _grant(r, 1, 0, {"hWr_0": "WriteOK E a p 1"}, 32)
        self.assertEqual([k for k, _ in grants], ["span0", "normal0"])
        self.assertIn("stores.write ok.hWr_0", grants[1][1])

    def test_pair_needs_alignment(self):
        r = Row(0, "stp", (1, 0, 21, 31, 22), "next", (1,))
        ok = {"hWr_0": "WriteNormalOK E a p 16"}
        with self.assertRaisesRegex(ValueError, "alignment"):
            _grant(r, 8, 0, ok, 32)
        ok["hAl_0"] = "aligned"
        _, grants = _grant(r, 8, 0, ok, 32)
        self.assertEqual(len(grants), 1)
        self.assertIn("ok.hAl_0", grants[0][1])

    def test_frame(self):
        r = Row(0, "ldp", (1, 2, 21, 31, 22), "next", (1,))
        self.assertIn("frame.subspan 16", _grant(r, 8, 0, {}, 32)[1][0][1])
        with self.assertRaisesRegex(ValueError, "frame"):
            _grant(r, 8, 0, {}, 31)

    def test_unknown_pointer(self):
        r = Row(0, "ldp", (1, 2, 21, 19, 22), "next", (1,))
        with self.assertRaisesRegex(ValueError, "cursor"):
            _grant(r, 8, 0, {}, 32)

    def test_signed_pair(self):
        pair = Row(0, "ldp", (1, 116, 9, 29, 8), "next", (2,))
        block = SimpleNamespace(start=0, idx=3)
        ok = {"hRead_1": "ReadOK s₀ V (baseOf (b3_g_1 base g sp fl V) sp 29#5 + "
                         "LoadStore.LdpOffset.offset (⟨1, 116, 9, 29, 8⟩)) 16 p"}
        def load(dst):
            rows = [Row(0, "ldrU", (1, 0, 31, dst), "next", (1,)), pair]
            return _grant(pair, 8, 1, ok, 32, block, rows)
        arg, terms = load(11)
        self.assertIn("(g[29] - 96#64) 16 8", arg)
        self.assertIn("unfold b3_g_1", terms[0][1])
        with self.assertRaisesRegex(ValueError, "changed pair base"):
            load(29)

    def test_offset_load(self):
        r = Row(0, "ldrU", (0, 8, 3, 1), "next", (1,))
        arg, terms = _grant(r, 4, 3, {}, 16)
        self.assertIn("g[3] + BitVec.ofNat 64 32", arg)
        self.assertEqual(terms, [("span3", "read3")])
        with self.assertRaisesRegex(ValueError, "alignment"):
            _grant(r, 8, 3, {}, 16)
