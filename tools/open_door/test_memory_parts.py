# SPDX-License-Identifier: Apache-2.0
"""Loads and stores of parts of the declared values."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from . import memory
from .memory_parts import Piece, field_parts
from .test_open_door import program

PAIR = "struct Pair size 8 align 4 [count : U32 @ 0, state : U32 @ 4]\n"
SET = PAIR + "memory (q : rwStruct Pair @ x0) (x : U64 @ x1) returns void"
GET = PAIR + "memory (q : roStruct Pair @ x0) returns U64 @ x0"
BYTES = "memory (d : roArray U8 @ x0 length 4) returns U32 @ x0"
PUT = "memory (d : rwArray U8 @ x0 length 4) (x : U32 @ x1) returns void"


def generate(source, word, *options):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        elf, mem = root / "f.elf", root / "f.mem"
        elf.write_bytes(program({"f": [word, 0xd65f03c0]}))
        mem.write_text(source)
        argv = ["memory", "--memory", str(mem), "--function", "f", "--elf", str(elf), "--out", tmp, *options]
        with patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()):
            memory.main()
        return (root / "OpenDoor/f/Memory.lean").read_text()


class PartTests(unittest.TestCase):
    def test_pieces(self):
        fields = [("a", 4, 0), ("b", 2, 4), ("c", 2, 6), ("d", 4, 8)]
        self.assertEqual(field_parts(fields, 2, 4, 2),
                         [[Piece(0, "a", 4, 2, 2), Piece(1, "b", 2, 0, 2)],
                          [Piece(2, "c", 2, 0, 2), Piece(3, "d", 4, 0, 2)]])

    def test_part(self):
        self.assertIn("BitVec.extractLsb' 8 8 m.q.count", generate(GET, 0x39400400))
        text = generate(SET, 0x39000401)
        self.assertIn("replaceBytes 4 m.q.count 1 1 (BitVec.setWidth 8 x1)", text)
        self.assertIn("replacePart (k := 1)", text)
        self.assertIn("else x.extractLsb' (8*j) 8", text)
        self.assertIn("Updated.miss", text)

    def test_pair(self):
        for word, value in ((0xf9000001, "x1"), (0xf900001f, "(0#64)")):
            text = generate(SET.replace("align 4", "align 8"), word)
            self.assertIn(f"count := (BitVec.extractLsb' 0 32 {value}), state := (BitVec.extractLsb' 32 32 {value})", text)
            self.assertIn("Updated.hit", text)
        text = generate(GET, 0xf9400000, "--any-address", "0")
        self.assertIn("@BitVec.append 32 32 m.q.state m.q.count", text)
        self.assertIn("p 8 1 ∧ ReadOK", text)

    def test_array(self):
        text = generate(BYTES, 0xb9400000, "--any-address", "0")
        self.assertIn("3 < m.d.length", text)
        self.assertIn("p 4 1 ∧ ReadOK", text)
        self.assertIn("@BitVec.append 8 24 (m.d.getD (0 + 3) 0)", text)
        self.assertIn("@BitVec.append 8 8 (m.d.getD (0 + 1) 0) (m.d.getD (0 + 0) 0)", text)
        text = generate(BYTES.replace("length 4", "length 8"), 0xb9400400, "--any-address", "0")
        self.assertIn("7 < m.d.length", text)
        self.assertIn("itemAt s dArray 4", text)

    def test_alignment(self):
        for src, word, reason in [(GET, 0xf9400000, "--any-address 0"), (SET, 0xf900001f, "alignment 8"),
                                  (SET, 0xf9000001, "alignment 8"), (PUT, 0xb9000001, "alignment 4"),
                                  (BYTES, 0xb9400000, "--any-address 0")]:
            with self.subTest(word=word), self.assertRaisesRegex(SystemExit, reason):
                generate(src, word)

    def test_wrong_option(self):
        with self.assertRaisesRegex(SystemExit, "for a store is not supported by memory yet"):
            generate(SET, 0xf9000001, "--any-address", "0")
        for word, i, msg in [(0x8b010000, "0", "not a load"), (0xf9400000, "3", "instructions 0 to 1")]:
            err = io.StringIO()
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(err):
                generate(SET, word, "--any-address", i)
            self.assertIn(msg, err.getvalue())

    def test_missing_bytes(self):
        for src, word, msg in [(GET.replace(", state : U32 @ 4", ""), 0xf9400000, "byte 4"),
                               (SET.replace("count : U32 @ 0, ", ""), 0xf9000001, "byte 0"),
                               (SET, 0xf9000401, "byte 8"), (BYTES.replace("4)", "3)"), 0xb9400000, "bytes 0 to 3"),
                               (PUT.replace("4)", "3)"), 0xb9000001, "bytes 0 to 3")]:
            with self.subTest(word=word), self.assertRaisesRegex(SystemExit, msg):
                generate(src, word)
