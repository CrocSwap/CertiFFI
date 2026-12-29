# SPDX-License-Identifier: Apache-2.0
"""Arguments at entry SP. The machine words here are little-endian AArch64 instructions."""
from pathlib import Path
import tempfile
import unittest

from . import memory, memory_ways
from .test_open_door import program, RET

SOURCE = ("struct Slots size 16 align 16 [ninth : U32 @ 0, tenth : U64 @ 8]\n"
          "memory (args : roStruct Slots @ sp) returns U32 @ x0")


def ways(words, source=SOURCE):
    with tempfile.TemporaryDirectory() as folder:
        elf = Path(folder) / "f.elf"
        elf.write_bytes(program({"f": [*words, RET]}))
        return memory.Writer("f", memory.read(source), source, "R").text(memory_ways.maker(elf, "f", []))


class StackArguments(unittest.TestCase):
    def test_low_word(self):
        text = ways([0xb94003e0])  # ldr w0,[sp]
        self.assertIn("⟨.belowSP 0, 16, 16, [⟨0, 4, 1, []⟩, ⟨8, 8, 1, []⟩], .read, false, false⟩", text)
        self.assertIn("result : r = m.args.ninth", text)
        self.assertIn("incomingAligned", text)

    def test_not_a_slot(self):
        with self.assertRaisesRegex(SystemExit, "multiple of 8"):
            memory.read(SOURCE.replace("@ 0", "@ 4"))

    def test_below_sp(self):
        with self.assertRaisesRegex(SystemExit, "below entry sp"):
            memory.read(SOURCE.replace("@ 0", "@ -8"))

    def test_only_read(self):
        for what in ("rwStruct", "outStruct"):
            with self.assertRaisesRegex(SystemExit, "only a roStruct"):
                memory.read(SOURCE.replace("roStruct", what))

    def test_stores(self):
        for words, frame in [([0xb90003e0], ""),  # str w0,[sp]
                             ([0xd10043ff, 0xf9000fe1, 0x910043ff], " stack 16")]:  # str x1,[sp,#24]
            with self.assertRaisesRegex(memory_ways.Gap, "writes a caller's slot"):
                ways(words, SOURCE + frame)

    def test_padding(self):
        with self.assertRaisesRegex(memory_ways.Gap, "not one field"):
            ways([0xf94003e0])  # ldr x0,[sp] reads four bytes beyond the U32

    def test_alignment_and_single_base(self):
        with self.assertRaisesRegex(SystemExit, "align 16"):
            memory.read(SOURCE.replace("align 16", "align 8"))
        with self.assertRaisesRegex(SystemExit, "one roStruct"):
            memory.read(SOURCE.replace("returns", "(more : roStruct Slots @ sp) returns"))
