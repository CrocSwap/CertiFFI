# SPDX-License-Identifier: Apache-2.0
"""What the author of a proof sees of the ways through a function, and what is refused. Without Lean: whether Lean accepts the proofs in the
text is not shown here."""
import pathlib
import re
import tempfile
import unittest

from tools.open_door import memory, memory_ways
from tools.open_door.test_memory import LOG
from tools.open_door.test_open_door import program

SHORT = LOG + "memory (l : rwStruct Log @ x0) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1) returns void position l.next in d"
RET = 0xD65F03C0


def ways(source, words, cuts=()):
    with tempfile.TemporaryDirectory() as d:
        elf = pathlib.Path(d) / "f.elf"
        elf.write_bytes(program({"f": words}))
        return memory.Writer("f", memory.read(source), source, "R").text(memory_ways.maker(elf, "f", list(cuts)))


def heads(text):
    return {m[1]: " ".join(m[0].split()) for m in re.finditer(r"theorem (way\d+) .*?:= by$", text, re.S | re.M)}


class WayTests(unittest.TestCase):
    def refused(self, source, words, *parts):
        with self.assertRaises(Exception) as stop:
            ways(source, words)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def test_a_store_of_the_zero_register_in_all_four_sizes(self):
        # A store of the zero register (xzr/wzr for x/w, strh/strb wzr for h/b) needs no fact about the
        # Arm processor (C-below, D4610). One text closes all four sizes: (Sail.BitVec.castWidth_eq _).trans rfl.
        Z = "struct Z size 16 align 8 [fb : U8 @ 0, fh : U16 @ 2, fw : U32 @ 4, fx : U64 @ 8]\n"
        src = Z + "memory (z : rwStruct Z @ x0) returns void"
        # strb wzr,[x0,#0]; strh wzr,[x0,#2]; str wzr,[x0,#4]; str xzr,[x0,#8]
        for size, word in (("b", 0x3900001f), ("h", 0x7900041f), ("w", 0xb900041f), ("x", 0xf900041f)):
            with self.subTest(size=size):
                t = ways(src, [word, RET])
                self.assertIn("(Sail.BitVec.castWidth_eq _).trans rfl", t)
                self.assertNotIn("data_b_zero", t)
                self.assertNotIn("data_h_zero", t)
                self.assertNotIn("_zero _", t)
                self.assertNotIn("stored_zero", t)

    def test_a_load_and_a_store_of_a_field(self):
        # ldr w2, [x0, #24]; add w2, w2, #1; str w2, [x0, #24]; ret
        way = heads(ways(SHORT, [0xb9401802, 0x11000442, 0xb9001802, RET]))["way0"]
        self.assertIn("(result : r = { m with l := { m.l with cap := (m.l.cap + 1#32) } })", way)
        self.assertNotIn("Block.base", way)

    def test_append_to_the_array(self):
        # ldr x2, [x0, #16]; str x1, [x2], #8; str x2, [x0, #16]; ret
        way = heads(ways(SHORT, [0xf9400802, 0xf8008441, 0xf9000802, RET]))["way0"]
        self.assertIn("(in1 : m.l.next < m.d.length)", way)
        self.assertIn("next := m.l.next + 1", way)
        self.assertIn("d := (m.d.set m.l.next x1)", way)

    def test_what_lean_finds_itself_stands_last(self):
        # ldr x2, [x0, #8]; ldr x3, [x2]; str x3, [x2, #8]; ret
        way = heads(ways(SHORT, [0xf9400402, 0xf9400043, 0xf9000443, RET]))["way0"]
        self.assertLess(way.index("(in1 : 0 < m.d.length)"), way.index("(ptr_d : m.l.buf = m0.l.buf := by rfl)"))
        self.assertLess(way.index("(result : "), way.index("(ptr_d : "))

    def test_an_index_register(self):
        # ldr x2, [x0, #8]; ldr x3, [x2, x1, lsl #3]; str x3, [x0]; ret
        way = heads(ways(SHORT, [0xf9400402, 0xf8617843, 0xf9000003, RET]))["way0"]
        self.assertIn("(in1 : x1.toNat < m.d.length)", way)
        self.assertIn("full := (m.d[x1.toNat])", way)
        # ldr x2, [x0, #8]; ubfiz x3, x1, #4, #32; ldr x3, [x2, x3]; str x3, [x0]; ret: 16 bytes are two elements
        way = heads(ways(SHORT, [0xf9400402, 0xd37c7c23, 0xf8636843, 0xf9000003, RET]))["way0"]
        self.assertIn("(in2 : 2 * (BitVec.setWidth 32 x1).toNat < m.d.length)", way)

    def test_a_number_that_does_not_count_elements_is_refused(self):
        # ldr x2, [x0, #8]; ldr x3, [x2, x1]; str x3, [x0]; ret
        self.refused(SHORT, [0xf9400402, 0xf8616843, 0xf9000003, RET], "does not count whole elements of d")

    def test_the_distance_of_two_pointers(self):
        # ldr x2, [x0, #8]; ldr x3, [x0, #16]; sub x3, x3, x2; asr x3, x3, #3; str x3, [x0]; ret
        way = heads(ways(SHORT, [0xf9400402, 0xf9400803, 0xcb020063, 0x9343fc63, 0xf9000003, RET]))["way0"]
        self.assertIn("full := (BitVec.ofNat 64 m.l.next)", way)
        # The same with asr #4: half as many.
        way = heads(ways(SHORT, [0xf9400402, 0xf9400803, 0xcb020063, 0x9344fc63, 0xf9000003, RET]))["way0"]
        self.assertIn("full := (BitVec.ofNat 64 (m.l.next / 2))", way)

    def test_an_address_as_a_value_needs_a_name(self):
        self.refused(SHORT, [0xf9000000, RET], "Add (l_at : U64 @ x0) to the memory line")        # str x0, [x0]
        named = SHORT.replace("(v : U64 @ x1)", "(v : U64 @ x1) (me : U64 @ x0)")
        text = ways(named, [0xf9000000, RET])
        self.assertIn("full := (lBlock.base s)", heads(text)["way0"])
        self.assertIn("(model m0 x1 (lBlock.base s))", text)
        # ldr x2, [x0, #8]; str x2, [x0]; ret: the address of an area behind a field is the field
        self.assertIn("full := m0.l.buf", heads(ways(SHORT, [0xf9400402, 0xf9000002, RET]))["way0"])

    def test_two_bracketed_terms_are_no_address(self):
        self.assertIsNone(memory_ways.pointer("(itemAt s dArray 0) + (x1)"))
        self.assertEqual(memory_ways.pointer("(itemAt s dArray (i + 1))"), ("pos", "d", "i + 1"))

    def test_refused(self):
        self.refused(SHORT, [0xf90007e1, RET], "own stack")                               # str x1, [sp, #8]
        self.refused(SHORT, [0xb9801802, RET], "keeps the sign")                          # ldrsw x2, [x0, #24]
        self.refused(SHORT, [0xf9400022, RET], "The memory line names nothing")           # ldr x2, [x1]
        self.refused(SHORT, [0xf9400c02, RET], "not one field")                           # ldr x2, [x0, #24]: 8 bytes of a field of 4
        self.refused(SHORT, [0xf9000801, RET], "is a position in d, but")                 # str x1, [x0, #16]
        self.refused(SHORT, [0xf9000040, RET], "reads x2")                                # str x0, [x2]


if __name__ == "__main__":
    unittest.main()
