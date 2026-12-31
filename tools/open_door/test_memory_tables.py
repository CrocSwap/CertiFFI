# SPDX-License-Identifier: Apache-2.0
"""Small machine code examples for the indexed reads of memory."""
import contextlib
import io
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

from . import memory, memory_ways
from .test_open_door import PC, program

RET = 0xd65f03c0
GRID = """memory (a : roArray U64 @ x0 length n) (n : U64 @ x1)
  (width : U64 @ x2) (row : U64 @ x3) (col : U64 @ x4) returns U64 @ x0"""
BOUND = "row.toNat * width.toNat + col.toNat < n.toNat"
PICK = """struct Cell size 8 align 8 [value : U64 @ 0]
memory (tab : roArray U64 @ x0 length 3) (idx : U64 @ x1)
  (cell : roStruct Cell @ tab[idx] or null) returns U64 @ x0"""
MADD = [0x9b021063, 0xf8637800, RET]


def emit(source, words, size=0, *, tables=None):
    with tempfile.TemporaryDirectory() as d:
        elf = pathlib.Path(d) / "f.elf"
        elf.write_bytes(program({"f": words}))
        writer = memory.Writer("f", memory.read(source), source, memory.RULES)
        if tables is not None:
            writer.bytes = tables
        elif size:
            writer.bytes = {"jumps": (PC + 0x200, bytes(size))}
        return writer.text(memory_ways.maker(elf, "f", []))


class Tables(unittest.TestCase):
    def test_requires(self):
        cond = "col.toNat < width.toNat ∧ " + BOUND
        self.assertEqual(memory.read(GRID + "\n  requires " + cond).requires, cond)
        with self.assertRaisesRegex(SystemExit, "not a struct line"):
            memory.read(GRID + "\nrequires " + cond)
        with self.assertRaisesRegex(SystemExit, "name 'requires'"):
            memory.read(GRID + " requires " + cond + " requires " + BOUND)
        text = emit(GRID + " requires " + cond, MADD)
        self.assertIn("theorem read0", text)
        self.assertIn("have bound := c.call.required.2", text)

    def test_wrap(self):
        for tail in ("", " requires col.toNat < width.toNat",
                     " requires col.toNat < width.toNat ∨ " + BOUND,
                     " requires (row * width + col).toNat < n.toNat"):
            with self.subTest(tail=tail):                   # No help from the tool: the author has to prove the bound of the number that may have wrapped.
                text = emit(GRID + tail, MADD)
                self.assertNotIn("theorem read0", text)
                self.assertIn("(in1 : (x4 + x3 * x2).toNat < m.a.length)", text)

    def test_table(self):
        source = "memory (state : U64 @ x0) (symbol : U64 @ x1) returns U32 @ x0 constants jumps : U8 length "
        # ADRP, ADD, ADD UXTB, UBFIZ, LDRB, RET.
        words = [0x90000002, 0x91080042, 0x8b210041, 0xd3780400, 0x38606820, RET]
        text = emit(source + "1024", words, 1024)
        self.assertIn("entryAt_shift_more", text)
        self.assertNotIn("(in4 :", text)
        self.assertIn("(in4 :", emit(source + "1023", words, 1023))                     # The last row is too short.
        self.assertRegex(emit(source + "1024", words[:3] + words[4:], 1024), r"\(in\d+ :")   # Any row.

    def pair(self, offset=32, gap=0, x_bound=16, y_bound=16):
        source = ("memory (x : U64 @ x0) (y : U64 @ x1) returns U64 @ x0 "
                  "constants wide : U16 length 16, small : U8 length 16 "
                  f"requires x.toNat < {x_bound} ∧ y.toNat < {y_bound}")
        # x2 = wide, x1 = x2 + y, ldrh [x2, x0, lsl #1], ldrb [x1, #offset].
        words = [0x90000002, 0x91080042, 0x8b010041, 0x78607842,
                 0x39400020 + (offset << 10), 0x8b000040, RET]
        return emit(source, words, tables={"wide": (PC + 0x200, bytes(32)),
                                           "small": (PC + 0x220 + gap, bytes(16))})

    def test_byte_after_wider_table(self):
        text = self.pair()
        self.assertIn("= wideAt x0.toNat", text)
        self.assertIn("= smallAt x1.toNat", text)
        self.assertIn("load_wide c.call", text)
        self.assertIn("load_small c.call", text)

    def test_masked_byte_after_wider_table(self):
        source = ("memory (x : U64 @ x0) returns U64 @ x0 "
                  "constants small : U8 length 16, wide : U16 length 16")
        # The AND result in x2 is added to wide before LDRB supplies the 32.
        words = [0x92400c02, 0x90000001, 0x91080021, 0xd3441c00, 0x8b020022,
                 0x78607821, 0x39408040, 0x8b000020, RET]
        text = emit(source, words, tables={"wide": (PC + 0x200, bytes(32)),
                                           "small": (PC + 0x220, bytes(16))})
        self.assertIn("(in6 : (x0 &&& 15#64).toNat < 16)", text)
        self.assertRegex(text, r"load_small c.call .* addr6 in6")

    def test_byte_in_gap(self):
        with self.assertRaisesRegex(memory_ways.Gap, "names nothing at this address"):
            self.pair(gap=1)

    def test_byte_past_end(self):
        # As for a single table, a dynamic index needs a proof at the actual length.
        self.assertIn("(in4 : x1.toNat < 16)", self.pair(y_bound=17))
        self.assertIn("(in4 : 1 + x1.toNat < 16)", self.pair(offset=33))
        with self.assertRaisesRegex(memory_ways.Gap, "names nothing at this address"):
            self.pair(offset=48)

    def test_first_index_cannot_enter_second_table(self):
        # wide[16] would start at small[0]. Its proof must still use wide's bound.
        text = self.pair(x_bound=17)
        self.assertIn("(in3 : x0.toNat < 16)", text)
        self.assertRegex(text, r"load_wide c.call .* addr3 in3")
        with self.assertRaisesRegex(memory_ways.Gap, "names nothing at this address"):
            self.pair(offset=31)  # y=1 could reach small, but the fixed part cannot.

    def test_only_the_selected_target(self):
        source = PICK + " requires idx.toNat < 3"
        text = emit(source, [0xf8617800, 0xb4000060, 0xf9400000, RET, 0xd2800000, RET])
        self.assertIn(".stored (.reg 0) (8 * Selection.ix.val)", text)
        self.assertIn("List Block := [tabBlock, cellBlock]", text)
        self.assertIn("m.cell = none", text)
        self.assertIn("m.cell = some y_cell", text)
        self.assertIn("idx.toNat = Selection.ix.val", text)
        memory.compared("f", text)

    def test_the_example_chooses_a_slot(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            (d / "f.elf").write_bytes(program({"f": [0xf8617800, 0xb4000060, 0xf9400000, RET, 0xd2800000, RET]}))
            (d / "f.mem").write_text(PICK + " requires idx.toNat < 3")
            argv = ["memory", "--elf", str(d / "f.elf"), "--function", "f", "--memory", str(d / "f.mem"), "--out", str(d), "--example", "--value"]
            with mock.patch.object(sys, "argv", argv[:-2]), contextlib.redirect_stdout(io.StringIO()):
                memory.main()
            with mock.patch.object(sys, "argv", [*argv, "idx=1"]), contextlib.redirect_stdout(io.StringIO()):
                memory.main()
            text = (d / "OpenDoor/f/Example.lean").read_text()
            self.assertIn("local instance : Selection := ⟨⟨1, by decide⟩⟩", text)
            self.assertEqual(text.count("theorem Example.can_hold : ¬ ∀ [Selection] (plan : AccessPlan)"), 1)
            with mock.patch.object(sys, "argv", [*argv, "idx=3"]), contextlib.redirect_stdout(io.StringIO()), self.assertRaisesRegex(SystemExit, "choose an index below 3"):
                memory.main()

    def test_unbounded(self):
        with self.assertRaisesRegex(SystemExit, "give the index a bound"):
            memory.read(PICK)

    def test_changed_table(self):
        source = PICK + " requires idx.toNat < 3"
        with self.assertRaisesRegex(SystemExit, "read-only table"):
            memory.read(source.replace("roArray", "rwArray"))
        with self.assertRaisesRegex(SystemExit, "without calls, stack, constants, variables"):
            memory.read(PICK + " variables ro n : U64 requires idx.toNat < 3")
        # str xzr, [x0, x1, lsl #3] before the lookup, despite the read-only description.
        with self.assertRaisesRegex(memory_ways.Gap, "write to the pointer table"):
            emit(source, [0xf821781f, 0xf8617800, 0xf9400000, RET])
