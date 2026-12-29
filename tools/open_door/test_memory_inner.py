# SPDX-License-Identifier: Apache-2.0
"""A fixed array inside a struct. Test the generated text separately from the Lean proofs."""
from pathlib import Path
import tempfile
import unittest

from . import memory, memory_ways
from .test_open_door import program

POOL = "struct Pool size 168 align 8 [used : U32 @ 0, limit : U32 @ 4, slot : U64 @ 8 count 16, tag : U8 @ 136 count 32]\n"
GET = POOL + "memory (q : roStruct Pool @ x0) (idx : U64 @ x1) returns U64 @ x0"
TAKE = POOL + "memory (q : rwStruct Pool @ x0) (v : U64 @ x1) returns void"
SET = POOL + "memory (q : rwStruct Pool @ x0) (idx : U64 @ x1) (v : U8 @ x2) returns void"
FIND = POOL + "memory (q : roStruct Pool @ x0) (t : U8 @ x1) returns U32 @ x0"
RET = 0xd65f03c0


def ways(source, words, cuts=()):
    with tempfile.TemporaryDirectory() as d:
        elf = Path(d) / "f.elf"
        elf.write_bytes(program({"f": words}))
        return memory.Writer("f", memory.read(source), source, "R").text(memory_ways.maker(elf, "f", list(cuts)))


class InnerTests(unittest.TestCase):
    def test_layout(self):
        text = ways(GET, [0x8b010c01, 0xf9400420, RET])
        for token in ["⟨8, 8, 16, []⟩, ⟨136, 1, 32, []⟩", "slot : List (BitVec 64)", "tag : List (BitVec 8)",
                      "slot_count : slot.length = 16", "fieldVector y.slot y.slot_count", "tag := c.2.2.2.1.toList",
                      "(in1 : x1.toNat < 16)", "r = (m.q.slot.getD x1.toNat 0)", "8 + 8 * x1.toNat"]:
            self.assertIn(token, text)

    def test_one_is_a_list(self):
        text = ways(GET.replace("count 16", "count 1"), [0x8b010c01, 0xf9400420, RET])
        self.assertIn("slot : List (BitVec 64)", text)
        self.assertIn("(in1 : x1.toNat < 1)", text)

    def test_set(self):
        text = ways(SET, [0x8b010000, 0x39022002, RET])
        self.assertIn("x1.toNat < 32", text)
        self.assertIn("tag := (m.q.tag.set x1.toNat (BitVec.setWidth 8 x2))", text)
        self.assertIn("Updated.element hi", text)
        self.assertIn("tag_count := by simp [m.q.tag_count]", text)

    def test_from_field(self):
        text = ways(TAKE, [0xb9400002, 0x8b224c03, 0x11000442, 0xf9000461, 0xb9000002, RET])
        self.assertIn("used := (m.q.used + 1#32), slot := (m.q.slot.set", text)
        self.assertIn("m.q.used))).toNat < 16", text)

    def test_loop(self):
        text = ways(FIND, [0x91022003, 0x12001c21, 0xd2800000, 0x14000004, 0x91000400, 0xf100801f,
                           0x540000a0, 0x38606862, 0x6b01005f, 0x54ffff61, RET, 0x12800000, RET], [7])
        self.assertIn("From7 plan E s m0", text)
        self.assertIn("in7 : x0.toNat < 32", text)
        self.assertIn("m.q.tag.getD x0.toNat 0", text)
        self.assertIn("136 + 1 * x0.toNat", text)

    def test_bad_layout(self):
        for old, new, reason in [("count 16", "count 0", "positive"), ("count 16", "count 17", "overlaps"),
                                 ("count 32", "count 33", "last field"), ("@ 8 count", "@ 9 count", "multiple"),
                                 ("slot : U64", "slot : Pool", "not a field"), ("struct Pool", "union Pool", "struct"),
                                 ("limit :", "slot_count :", "length"), ("count 16", "count -1", "not a field")]:
            with self.subTest(new=new), self.assertRaisesRegex(SystemExit, reason):
                memory.read(GET.replace(old, new))

    def test_wrong_address(self):
        for words, reason in [([0x8b010001, 0xf9400420], "index counts 1 bytes"),
                              ([0x8b010c01, 0xf9400820], "no array field"),
                              ([0xf9400400], "whole element at an index")]:
            with self.subTest(words=words), self.assertRaisesRegex(Exception, reason):
                ways(GET, words + [RET])
