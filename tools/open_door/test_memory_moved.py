# SPDX-License-Identifier: Apache-2.0
"""Movable ELF constants in memory. Lean checks the way and arithmetic separately."""
import contextlib
import io
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import memory
from .test_shifted import RET, add_imm, adr, adrp, ldr_uoff, ldr_vec, program

HEAD = "memory (x : U32 @ x0) returns U32 @ x0"
TAB = " constants tab = 0x1800 : U8 length 16"


def emit(words, tables=TAB, *, example=False, symbols=(), options=()):
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        elf = root / "f.so"
        data = bytearray(program((*words, RET), symbols=symbols))
        data[0x1800:0x1810] = bytes(range(16))
        elf.write_bytes(data)
        desc = root / "f.mem"
        desc.write_text(HEAD + tables + " anywhere")
        argv = ["memory", "--elf", str(elf), "--function", "f", "--memory", str(desc), "--out", folder, *options]
        if example:
            (root / "OpenDoor/f").mkdir(parents=True)
            argv.append("--example")
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()):
            memory.main()
        text = (root / "OpenDoor/f" / ("Example.lean" if example else "Memory.lean")).read_text()
        if not example:
            memory.compared("f", text)
        return text


class MovedTables(unittest.TestCase):
    def test_forms_and_widths(self):
        for size in range(4):
            desc = f" constants tab = 0x1800 : U{8 << size} length {16 >> size}"
            for words in ([adr(1, 0x800), ldr_uoff(size, 0, 1, 0)],
                          [adrp(1, 0), ldr_uoff(size, 0, 1, 0x800)],
                          [adrp(1, 0), add_imm(2, 1, 0x800), ldr_uoff(size, 0, 2, 0)]):
                with self.subTest(words=words):
                    text = emit(words, desc)
                    self.assertIn("Claim.Anywhere fun base => WorksWith [] base [tab_] (code base) []", text)
                    self.assertIn(f"entryAt base tab_ {1 << size} i", text)
                    self.assertIn("load_tab c.page c.lowBase", text)
                    self.assertIn("pc_moved", text)
                    self.assertNotIn("MemoryMasks", text)

    def test_index(self):
        words = [0x92400c00, adrp(1, 0), add_imm(1, 1, 0x800), 0x38616800]
        text = emit(words)
        self.assertIn("MemoryMasks", text)
        self.assertIn("(in3 : (x0 &&& 15#64).toNat < 16)", text)
        self.assertIn("entryAt_shift64 base tab_", text)
        self.assertIn(".toNat < 15)", emit(words, TAB.replace("16", "15")))
        example = emit(words, example=True)
        self.assertIn("if 268441600 ≤ i ∧ i < 268441616", example)
        self.assertIn("SmallWith [tab_] (code 0x10000000)", example)
        self.assertIn("constantAreas 0x10000000 [tab_]", example)
        self.assertIn("fileDataPages_at", example)
        self.assertIn("theorem Example.can_hold", example)

    def test_alias(self):
        symbols = [struct.pack("<IBBHQQ", 3, 1, 0, 1, 0x1800, 16)]
        words = [adr(1, 0x800), ldr_uoff(0, 0, 1, 0)]
        text = emit(words, TAB.replace("0x1800", "g"), symbols=symbols)
        self.assertEqual(memory.named_constants(text), [("tab", "g", 0x1800, tuple(range(16)))])
        with self.assertRaisesRegex(SystemExit, "16 bytes"):
            emit(words, " constants tab = g : U8 length 15", symbols=symbols)

    def test_between_tables(self):
        tables = " constants aa = 0x1800 : U32 length 4, bb = 0x1900 : U32 length 5"
        words = [adr(1, 0x800), 0x92400400, 0x8b000821, ldr_uoff(2, 2, 1, 256), ldr_uoff(2, 0, 1, 260)]
        text = emit(words, tables)
        self.assertIn("entryAt_shift_table base aa_ bb_", text)
        self.assertIn("entryAt_other base aa_ bb_", text)
        self.assertIn("SmallWith [aa_, bb_]", emit(words, tables, example=True))

    def test_names_that_the_file_uses_itself(self):
        words = [adrp(1, 0), add_imm(1, 1, 0x800), ldr_uoff(0, 0, 1, 0)]
        for n in ("low", "page"):
            with self.subTest(n):
                text = emit(words, f" constants {n} = 0x1800 : U8 length 16")
                self.assertIn(f"theorem load_{n} (page' : base.toNat % 4096 = 0) (low' : base.toNat < 2^54) ", text)
                self.assertIn("Constant.start_mod page' low' ", text)
        with self.assertRaisesRegex(SystemExit, "the name base is taken"):
            emit(words, " constants base = 0x1800 : U8 length 16")

    def test_refusals(self):
        pos = ("struct S size 8 align 8 [ptr : U64 @ 0]\n"
               "memory (l : roStruct S @ x0) (d : roArray U8 @ x1 length 8) returns void position l.ptr in d")
        for word, source in [("calls", HEAD + " stack 16 calls h" + TAB),
                             ("assumes", HEAD + " stack 16 assumes h" + TAB),
                             ("signed", HEAD + TAB + " signed"),
                             ("variables", HEAD + TAB + " variables ro counter : U64"),
                             ("position", pos + TAB)]:
            with self.subTest(word=word), self.assertRaisesRegex(SystemExit, f"does not support `{word}`"):
                memory.read(source + " anywhere")
        with self.assertRaisesRegex(SystemExit, "vector registers"):
            emit([adrp(1, 0), ldr_vec(3, 0, 1, 0x800)])
        with self.assertRaisesRegex(SystemExit, "--any-address"):
            emit([adrp(1, 0), ldr_uoff(0, 0, 1, 0x800)], options=["--any-address", "1"])
