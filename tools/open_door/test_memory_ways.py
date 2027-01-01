# SPDX-License-Identifier: Apache-2.0
"""What the author of a proof sees of the ways through a function, and what is refused. Without Lean: whether Lean accepts the proofs in the
text is not shown here."""
import contextlib
import io
import sys
import pathlib
import re
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, memory, memory_ways
from tools.open_door.test_check import laid
from tools.open_door.test_memory import LOG
from tools.open_door.test_open_door import PC, program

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

    def test_a_store_that_moves_its_address_before(self):
        a = "memory (a : rwArray U64 @ x0 length 4) (v : U64 @ x1) returns void"
        # str x1, [x0, #8]!; str xzr, [x0, #8]
        self.assertIn("r = { m with a := ((m.a.set 1 x1).set 2 (0#64)) }", heads(ways(a, [0xF8008C01, 0xF900041F, RET]))["way0"])
        self.refused(a, [0xF8004C01, RET], "4")             # str x1, [x0, #4]!: half an element
        # while (p != a) *--p = v; from gcc: add x2, x0, x2, lsl #3; cmp x0, x2; b.eq; str x1, [x2, #-8]!; cmp x0, x2; b.ne; ret
        down = heads(ways("memory (a : rwArray U64 @ x0 length n) (v : U64 @ x1) (n : U64 @ x2) returns void",
                          [0x8B020C02, 0xEB02001F, 0x54000080, 0xF81F8C41, 0xEB02001F, 0x54FFFFC1, RET], cuts=[3]))
        self.assertIn("(next : From3 plan E s m0 r { m with a := (m.a.set (x2 - 1) x1) } x1 (x2 - 1))", down["way2"])
        s = "memory (a : roArray U64 @ x1 length 1) returns U64 @ x0 stack 32"
        # sub sp, sp, #16; str xzr, [sp], #-16; ldr x0, [sp, #16]; add sp, sp, #32
        self.assertIn("0#64", heads(ways(s, [0xD10043FF, 0xF81F07FF, 0xF9400BE0, 0x910083FF, RET]))["way0"])
        self.refused(s, [0xD10083FF, 0xF81F07FF, 0x9100C3FF, RET], "uses 48 bytes of its own stack behind this instruction, and the description says stack 32")
        self.refused(s, [0xF81F07FF, 0x910043FF, RET], "own stack")     # the 8 bytes at the entry's SP belong to the caller

    def test_a_function_that_takes_and_returns_only_numbers(self):
        numbers = "memory (a : U32 @ x0) (b : U32 @ x1) returns U32 @ x0"
        text = ways(numbers, [0x4A010000, 0x11001C00, RET])         # eor w0, w0, w1; add w0, w0, #7
        self.assertIn("(result : r = (((BitVec.setWidth 32 x0) ^^^ (BitVec.setWidth 32 x1)) + 7#32))", heads(text)["way0"])
        self.assertIn("Works code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 0) none (value model)", text)
        self.assertIn("abbrev blocks : List Block := []", text)
        self.assertIn("abbrev arrays : List ArrayArg := []", text)
        # ldr w0, [x0]; and str w1, [x0]: the description names no memory, so neither gets through.
        for word in (0xB9400000, 0xB9000001):
            self.refused(numbers, [word, RET], "The memory line names nothing at this address")
        for line, why in (("returns void", "there is nothing to prove"), ("returns U32 @ x0 stack 16 assumes g", "no struct and no array")):
            with self.assertRaisesRegex(SystemExit, why):
                ways("memory (a : U32 @ x0) " + line, [RET])

    def test_a_load_and_a_store_of_a_field(self):
        # ldr w2, [x0, #24]; add w2, w2, #1; str w2, [x0, #24]; ret
        way = heads(ways(SHORT, [0xb9401802, 0x11000442, 0xb9001802, RET]))["way0"]
        self.assertIn("(result : r = { m with l := { m.l with cap := (m.l.cap + 1#32) } })", way)
        self.assertNotIn("Block.base", way)

    def test_a_byte_with_index_and_address_in_either_order(self):
        source = "memory (a : roArray U8 @ x0 length n) (n : U64 @ x2) (pos : U64 @ x1) returns U32 @ x0"
        # ldrb w0, [x0, x1]; ret  and  ldrb w0, [x1, x0]; ret
        plain, turned = (ways(source, [word, RET]) for word in (0x38616800, 0x38606820))
        self.assertEqual(heads(plain)["way0"], heads(turned)["way0"])
        self.assertIn("(BitVec.add_comm _ _).trans", turned)
        self.assertNotIn("(BitVec.add_comm _ _).trans", plain)
        # ldrh w0, [x1, x0, lsl #1]; ret: two bytes for each step of the address, not of the index
        self.refused(source.replace("U8", "U16"), [0x78607820, RET], "The memory line names nothing at this address")

    def test_two_tables_side_by_side_read_through_one_address(self):
        source = "memory (pos : U64 @ x1) returns U32 @ x0 constants one : U32 length 4, two : U32 length 4"
        # and x1, x1, #3; adrp x2, .; add x2, x2, #0x200; add x2, x2, x1, lsl #2; ldr w0, [x2, #16]; ret
        words = [0x92400421, 0x90000002, 0x91080042, 0x8b010842, 0xb9401040, RET]

        def text(place):
            with tempfile.TemporaryDirectory() as d:
                elf = pathlib.Path(d) / "f.elf"
                elf.write_bytes(program({"f": words}))
                w = memory.Writer("f", memory.read(source), source, "R")
                page = PC // 4096 * 4096
                w.bytes = {"one": (page + 0x200, (1, 0, 0, 0) * 4), "two": (page + place, (2, 0, 0, 0) * 4)}
                return w.text(memory_ways.maker(elf, "f", []))

        way = heads(text(0x210))["way0"]        # `one` ends where `two` begins: 16 bytes behind entry k of `one` stands entry k of `two`.
        self.assertIn("(two (x1 &&& 3#64).toNat)", way)
        self.assertIn(": (x1 &&& 3#64).toNat < 4)", way)
        self.assertNotIn("(one ", way)
        with self.assertRaisesRegex(Exception, "a load 16 bytes behind the start of one, which has 16 bytes"):
            text(0x220)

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
        # ldr x2, [x0, #8]; ldr x3, [x2, w1, uxtw]; str x3, [x0]; ret (32-bit index stays refused)
        self.refused(SHORT, [0xf9400402, 0xf8614843, 0xf9000003, RET], "does not count whole elements of d")

    def test_the_distance_of_two_pointers(self):
        # ldr x2, [x0, #8]; ldr x3, [x0, #16]; sub x3, x3, x2; asr x3, x3, #3; str x3, [x0]; ret
        way = heads(ways(SHORT, [0xf9400402, 0xf9400803, 0xcb020063, 0x9343fc63, 0xf9000003, RET]))["way0"]
        self.assertIn("full := (BitVec.ofNat 64 m.l.next)", way)
        # The same with asr #4: half as many.
        way = heads(ways(SHORT, [0xf9400402, 0xf9400803, 0xcb020063, 0x9344fc63, 0xf9000003, RET]))["way0"]
        self.assertIn("full := (BitVec.ofNat 64 (m.l.next / 2))", way)

    TALLY = [0xAA0003E2, 0xD2800000, 0xEB01005F, 0x540000A2, 0xF8408443, 0x8B030000, 0xEB02003F, 0x54FFFFA8, RET]      # gcc: while (p < end) s += *p++;

    def test_a_pointer_that_walks_to_an_end_pointer(self):
        d = "memory (d : roArray U64 @ x0 endAt x1) returns U64 @ x0"
        text = ways(d, self.TALLY, cuts=[4])
        self.assertIn("abbrev dArray : ArrayArg := ⟨8, .reg 0, .endAt 1, .read⟩", text)
        self.assertIn("t.g[1] = (itemAt s dArray m0.d.length) → t.g[2] = (itemAt s dArray x2)", text)       # x1 has no name
        self.assertIn("x1 is the address behind the last element of `d`", text)
        way = heads(text)
        self.assertIn("(when3 : m.d.length ≤ 0)", way["way0"])
        self.assertIn("(in4 : x2 < m.d.length) (when7 : x2 + 1 < m.d.length) (next : From4 plan E s m0 r m (x0 + (m.d[x2])) (x2 + 1))", way["way2"])
        # while (end > p) s = 3 * s + *--end: the end pointer itself walks, so it becomes a position
        down = heads(ways(d.replace("U64 @ x0 endAt", "U32 @ x0 endAt"),
                          [0xAA0003E3, 0xD2800000, 0xEB03003F, 0x540000C9, 0xB85FCC22, 0x8B000400, 0x8B000040, 0xEB01007F, 0x54FFFF83, RET], cuts=[4]))
        self.assertIn("(next : From4 plan E s m0 r m (0#64) m0.d.length)", down["way1"])
        self.assertIn("(in4 : 1 ≤ x1 ∧ x1 - 1 < m.d.length) (when8 : 0 < x1 - 1)", down["way2"])

    def test_what_an_end_pointer_does_not_allow(self):
        d = "memory (d : roArray U64 @ x0 endAt x1) returns U64 @ x0"
        # ldr x0, [x1]: the element behind the end. The author would have to show a false sentence.
        self.assertIn("(in0 : m0.d.length < m.d.length)", heads(ways(d, [0xF9400020, RET]))["way0"])
        self.refused(d, [0xAA0103E0, RET], "the address of an element of d as a number")            # mov x0, x1
        with self.assertRaises(Exception) as stop:
            ways(d.replace("U64 @ x0 endAt", "U32 @ x0 endAt"), self.TALLY, cuts=[4])
        self.assertIn("8 bytes at a time from d, whose elements have 4", str(stop.exception))

    def test_an_insertion_sort_walks_down(self):
        # add x5, x2, x0 in the inner loop: the address is the second operand.
        words = [0xD2800027, 0xEB07003F, 0x54000289, 0xD503201F, 0xAA0703E2, 0x8B070005, 0x14000004, 0x390000C4, 0x38226803, 0xB4000142, 0xD1000442, 0x394000A3,
                 0xAA0503E6, 0x8B000045, 0x12001C63, 0x38626804, 0x12001C84, 0x6B04007F, 0x54FFFEA3, 0x910004E7, 0xEB07003F, 0x54FFFDE1, RET]
        text = ways("memory (d : rwArray U8 @ x0 length n) (n : U64 @ x1) returns void", words, cuts=[4, 10])
        self.assertIn("(next : From10 plan E s m0 r m x1 x7 (x7.toNat + 1) x7)", heads(text)["way2"])
        self.assertIn("(BitVec.add_comm _ _).trans (", text)
        # The condition has the elements, the proof their names: simp alone does not see that they are the same.
        self.assertIn("narrow32] <;> rfl))).trans (decide_eq_true when18)", text)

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
        self.refused(SHORT, [0xf9400022, RET], "The memory line names nothing")           # ldr x2, [x1]
        self.refused(SHORT, [0xf9400c02, RET], "not one field")                           # ldr x2, [x0, #24]: 8 bytes of a field of 4
        self.refused(SHORT, [0xf9000801, RET], "is a position in d, but")                 # str x1, [x0, #16]
        self.refused(SHORT, [0xf9000040, RET], "reads x2")                                # str x0, [x2]

    def test_array_behind_a_struct_that_may_be_null(self):
        vec = "struct Row size 16 align 8 [data : U64 @ 0, len : U64 @ 8]\n"
        ro = vec + "memory (v : roStruct Row @ x0 or null) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        rw = vec + "memory (v : rwStruct Row @ x0 or null) (d : rwArray U64 @ v.data length v.len) returns U64 @ x0"
        # Direct load from an array behind an or-null struct (get_first).
        get_first = [0xAA0003E1, 0xB40000C0, 0xF9400400, 0xB4000060, 0xF9400020, 0xF9400000, RET, 0xD2800000, RET]
        out_ro = ways(ro, get_first)
        ws = heads(out_ro)
        self.assertIn("(when1 : m.v = none)", ws["way0"])
        self.assertIn("(there_v : m.v = some y_v)", ws["way2"])
        self.assertIn("(in5 : 0 < m.d.length)", ws["way2"])
        self.assertIn("(ptr_d : ∀ y0, m0.v = some y0 → y_v.data = y0.data := by simp_all)", ws["way2"])
        self.assertIn("result : r = (m.d[0])", ws["way2"])
        # Direct store to a writable array behind an or-null struct (bump_first).
        bump_first = [0xAA0003E1, 0xB4000100, 0xF9400400, 0xB40000A0, 0xF9400021, 0xF9400020, 0x91000400, 0xF9000020, RET, 0xD2800000, RET]
        out_rw = ways(rw, bump_first)
        ws_rw = heads(out_rw)
        self.assertIn("(there_v : m.v = some y_v)", ws_rw["way2"])
        self.assertIn("d := (m.d.set 0 ((m.d[0]) + 1#64))", ws_rw["way2"])
        self.assertIn("store_d", out_rw)
        # Refusal: returning the address of an array behind an or-null struct as a number (cbz x0, +8; ldr x0, [x0]; ret).
        self.refused(ro, [0xB4000040, 0xF9400000, RET], "the address of d, which stands behind a pointer that may be NULL, as a number")
        # Refusal: writing to the pointer field of an array behind an or-null struct and then loading it (cbz x0, +16; str xzr, [x0]; ldr x1, [x0]; ldr x0, [x1]; ret).
        self.refused(rw, [0xB4000080, 0xF900001F, 0xF9400001, 0xF9400020, RET], "v.data is the address of d, and the function has written to it")


    def test_a_load_that_moves_its_pointer_writes_the_value_first(self):
        # ldr x1, [x0], #8; mov x0, x1; ret. Paths.lean writes x1, then x0.
        source = "memory (a : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
        text = ways(source, [0xF8408401, 0xAA0103E0, RET])
        self.assertIn("congr_two (fun x y => (t.g.setIfInBounds 1 x).setIfInBounds 0 y) (Transfer.loadX _)", text)
        self.assertIn("((t.g.setIfInBounds 1 (m.a[0])).setIfInBounds 0 (itemAt s aArray 1))", text)
        # ldr x1, [x0], #-8: the pointer goes back by one element, and nothing is said of an element there.
        text = ways(source, [0xF85F8401, 0xAA0103E0, RET])
        self.assertIn("congr_two (fun x y => (t.g.setIfInBounds 1 x).setIfInBounds 0 y) (Transfer.loadX _)", text)
        self.assertIn("((t.g.setIfInBounds 1 (m.a[0])).setIfInBounds 0 (itemAt s aArray 0 - BitVec.ofNat 64 (aArray.size * 1)))", text)
        self.refused(source, [0xF85FC401, 0xAA0103E0, RET], "moves by -4 bytes")
        self.refused(source, [0xF8404401, 0xAA0103E0, RET], "moves by 4 bytes")


    def test_frame_branch_and_store_use_rw_not_rfl(self):
        # str x19, [sp, #-16]!; cbz x1, +12; mov w1, #7; str w1, [x0]; ldr x19, [sp], #16; ret
        src = "memory (a : rwArray U32 @ x0 length n) (n : U64 @ x1) returns void stack 16"
        t = ways(src, [0xf81f0ff3, 0xb4000061, 0x528000e1, 0xb9000001, 0xf84107f3, RET])
        self.assertIn("have write1 : (path0.after1 img t).g = (path0.after0 img t).g := by rw [path0.after1]", t)
        self.assertIn("have write3 : (path1.after3 img t).g = (path1.after2 img t).g := by rw [path1.after3]", t)
        self.assertNotRegex(t, r"have write\d+ : \(path\d+\.after\d+ [^=]+ = [^=]+ := rfl\b")

    def test_apart_stack_uses_original_bound_not_simpa(self):
        # str x19, [sp, #-16]!; cmp x1, #1; b.ls +12; mov w1, #7; str w1, [x0, #4]; ldr x19, [sp], #16; ret
        src = "memory (a : rwArray U32 @ x0 length n) (n : U64 @ x1) returns void stack 16"
        t = ways(src, [0xf81f0ff3, 0xf100043f, 0x54000069, 0x528000e1, 0xb9000401, 0xf84107f3, RET])
        self.assertIn("(le_length in4 (a_length now))", t)
        self.assertNotRegex(t, r"\(by simpa using in\d+\)")

    def test_loaded_32bit_index_into_byte_array_parenthesizes_trans(self):
        # ldr w1, [x1]; ldrb w0, [x0, w1, uxtw]; ret  and  ldrb w0, [x0, w1, sxtw]; ret
        src = "memory (a : roArray U8 @ x0 length 8) (b : roArray U32 @ x1 length 4) returns U8 @ x0"
        for insn, rule in ((0x38614800, "index_low"), (0x3861c800, "index_signed")):
            with self.subTest(rule=rule):
                t = ways(src, [0xb9400021, insn, RET])
                self.assertIn(f"(({rule} (rm := 1) (k := 0)", t)
                self.assertIn("(narrow32 (m.b[0])))).trans (BitVec.shiftLeft_zero _)", t)

    def test_addextend_shift0_omits_shift_before_shiftLeft_zero(self):
        # ldr w1, [x1]; add x1, x0, w1, uxtw; ldrb w0, [x1, #1]; ret
        src = "memory (a : roArray U8 @ x0 length 8) (b : roArray U32 @ x1 length 4) returns U8 @ x0"
        t = ways(src, [0xb9400021, 0x8b214001, 0x39400420, RET])
        self.assertNotIn("congrArg (fun z => _ + (BitVec.setWidth 64 z) <<< (0 : Nat)) (narrow_wide", t)
        self.assertIn("(congrArg (fun z => _ + BitVec.setWidth 64 z) (narrow_wide (by decide) (m.b[0]))).trans (congrArg (fun z => _ + z) (BitVec.shiftLeft_zero _).symm)", t)

    def test_ubfm_narrows_loaded_32bit_index(self):
        # ldr w1, [x1]; ubfiz x1, x1, #3, #32; add x2, x0, x1; ldr w0, [x0, x1]; ldr w1, [x2, #4]; add w0, w0, w1; ret
        src = "memory (a : roArray U32 @ x0 length n) (b : roArray U32 @ x1 length 4) (n : U64 @ x2) returns U32 @ x0"
        t = ways(src, [0xb9400021, 0xd37d7c21, 0x8b010002, 0xb8616800, 0xb9400441, 0x0b010000, RET])
        self.assertIn("(in3 : 2 * (m.b[0]).toNat < m.a.length)", t)
        self.assertIn("(result : r = ((m.a[2 * (m.b[0]).toNat]) + (m.a[2 * (m.b[0]).toNat + 1])))", t)

    def test_pointer_keeps_a_place_whose_brackets_do_not_go_around_all_of_it(self):
        for text, place in (("(itemAt s aArray (BitVec.setWidth 64 x1).toNat)", "(BitVec.setWidth 64 x1).toNat"), ("(itemAt s aArray (2 * i))", "2 * i"),
                            ("(itemAt s aArray i)", "i")):
            self.assertEqual(memory_ways.pointer(text), ("pos", "a", place))
        self.assertEqual(memory_ways.pointer("(tableAt (BitVec.setWidth 64 x1).toNat)"), ("pos", "table'", "(BitVec.setWidth 64 x1).toNat"))

    def test_scalar_reduce_keeps_rfl_without_same_file(self):
        from tools.open_door import paths
        from walk_gen.safety import linked
        from walk_gen.safety.scalar import Entry, reduce
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "f.elf"
            elf.write_bytes(program({"f": [0xf81f0ff3, 0xb4000041, 0xf84107f3, RET]}))
            fn = linked.load_image(str(elf), ["f"], frozenset())["f"]
        prog = paths.program(fn.rows, [0])
        entry = Entry({0: "x0", 1: "x1"}, {0: "h0", 1: "h1"}, "t", "t.g", None, True)
        res = reduce(prog, 0, [1], entry, structs=None, decisions=lambda *a: [])
        self.assertEqual(res.proof, ["have write0 : (path0.after1 img t).g = t.g := rfl"])



    def test_form1_shifted_items_and_downward_walks(self):
        arr = "memory (a : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        # Folded negative constant behind index: sxtw x3, w1; lsl x3, x3, #3; sub x3, x3, #8; ldr x0, [x0, x3]; ret
        t = ways(arr, [0x93407c23, 0xd37df063, 0xd1002063, 0xf8636800, RET])
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryItems", t)
        self.assertIn("itemAt_add_sub_neg", t)
        self.assertIn("itemAt_sub", t)
        w0 = heads(t)["way0"]
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", w0)
        self.assertIn("result : r = (m.a[(BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1])", w0)
        # Folded negative constant in front of index: mov x3, #-8; sxtw x2, w1; lsl x2, x2, #3; add x3, x3, x2; ldr x0, [x0, x3]; ret
        t = ways(arr, [0x928000e3, 0x93407c22, 0xd37df042, 0x8b020063, 0xf8636800, RET])
        self.assertIn("itemAt_add_left_neg", t)
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", heads(t)["way0"])
        # Folded positive constant (a[n+1]): sxtw x3, w1; lsl x3, x3, #3; add x3, x3, #8; ldr x0, [x0, x3]; ret
        t = ways(arr, [0x93407c23, 0xd37df063, 0x91002063, 0xf8636800, RET])
        self.assertIn("itemAt_add_right_pos", t)
        w0 = heads(t)["way0"]
        self.assertIn("(BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat + 1 < m.a.length", w0)
        self.assertIn("result : r = (m.a[(BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat + 1])", w0)
        # Negative unscaled offset: add x2, x0, w1, sxtw #3; ldur x0, [x2, #-8]; ret
        t = ways(arr, [0x8b21cc02, 0xf85f8040, RET])
        self.assertIn("itemAt_add_neg_eq", t)
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", heads(t)["way0"])
        # Base shifted back before indexed load (bn_correct_top_consttime pattern): sub x2, x0, #8; ldr x0, [x2, w1, sxtw #3]; ret
        t = ways(arr, [0xd1002002, 0xf861d840, RET])
        self.assertIn("itemAt_back_add_index", t)
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", heads(t)["way0"])
        # Downward pre-index (bn_correct_top pattern): add x2, x0, w1, sxtw #3; ldr x0, [x2, #-8]!; ret
        t = ways(arr, [0x8b21cc02, 0xf85f8c40, RET])
        self.assertIn("itemAt_add_neg_eq", t)
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", heads(t)["way0"])
        # Downward post-index holding one item in front of the array and comparing with a - 8:
        # sub x4, x0, #8; ldr x3, [x0], #-8; cmp x0, x4; b.ne +12; mov x0, x3; ret; mov x0, #0; ret
        t = ways(arr, [0xd1002004, 0xf85f8403, 0xeb04001f, 0x54000061, 0xaa0303e0, RET, 0xd2800000, RET])
        self.assertIn("itemAt_add_neg", t)
        self.assertIn("itemAt_back_inj", t)
        w0 = heads(t)["way0"]
        self.assertIn("(in1 : 0 < m.a.length)", w0)
        self.assertNotIn("1 ≤ 0", w0)
        # Comparing a shifted-back address with an unshifted address:
        # add x2, x0, #8; sub x2, x2, #8; cmp x2, x0; b.ne +12; mov x0, #1; ret; mov x0, #0; ret
        t = ways(arr, [0x91002002, 0xd1002042, 0xeb00005f, 0x54000061, 0xd2800020, RET, 0xd2800000, RET])
        self.assertIn("itemAt_back_eq_inj", t)

    def test_form1_traps_and_refusals(self):
        arr = "memory (a : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        arr_u = "memory (a : roArray U64 @ x0 length n) (n : U32 @ x1) returns U64 @ x0"
        # Trap 1: Nat subtraction underflow — reading at a - 1 must require 1 ≤ 0, never silently read a[0].
        t = ways(arr, [0xd1002002, 0xf9400040, RET])  # sub x2, x0, #8; ldr x0, [x2]; ret
        self.assertIn("(in1 : 1 ≤ 0 ∧ 0 - 1 < m.a.length)", heads(t)["way0"])
        t = ways(arr, [0x8b21cc02, 0xf85f0040, RET])  # add x2, x0, w1, sxtw #3; ldur x0, [x2, #-16]; ret
        self.assertIn("2 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 2 < m.a.length", heads(t)["way0"])
        # Trap 2: 32-bit sxtw wrap (INT_MIN - 1 = +2^31-1, not INT_MIN - 1 in Z) and uxtw wrap (0 - 1 = 2^32-1, not 0).
        t_sx = ways(arr, [0x51000421, 0xf861d800, RET])    # sub w1, w1, #1; ldr x0, [x0, w1, sxtw #3]; ret
        self.assertIn("(in1 : (BitVec.signExtend 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.setWidth 32 x1) - 1#32)))).toNat < m.a.length)", heads(t_sx)["way0"])
        self.assertNotIn(" - 1 < m.a.length", t_sx)
        t_ux = ways(arr_u, [0x51000421, 0xf8615800, RET])  # sub w1, w1, #1; ldr x0, [x0, w1, uxtw #3]; ret
        self.assertIn("(in1 : (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.setWidth 32 x1) - 1#32)))).toNat < m.a.length)", heads(t_ux)["way0"])
        self.assertNotIn(" - 1 < m.a.length", t_ux)
        # Trap 3: downward walk ending 1 item before array — holding it is allowed, loading there requires 1 ≤ 0.
        t_hold = ways(arr, [0xf85f8403, 0xaa0303e0, RET])  # ldr x3, [x0], #-8; mov x0, x3; ret
        self.assertIn("(in0 : 0 < m.a.length)", heads(t_hold)["way0"])
        self.assertNotIn("1 ≤ 0", t_hold)
        t_over = ways(arr, [0xf85f8403, 0xf9400000, RET])  # ldr x3, [x0], #-8; ldr x0, [x0]; ret
        self.assertIn("(in1 : 1 ≤ 0 ∧ 0 - 1 < m.a.length)", heads(t_over)["way0"])
        # Returning a shifted-back pointer as a number or storing it in a position field is refused.
        self.refused(arr, [0xd1002000, RET], "the address of an element of a as a number")
        self.refused(SHORT, [0xf9400402, 0xd1002042, 0xf9000802, RET], "is a position in d, but")
        # Misaligned negative offset or writeback step is refused.
        self.refused(arr, [0xf85fc000, RET], "-4 bytes behind an element of a is not the start of an element")
        self.refused(arr, [0xf85fc403, 0xaa0303e0, RET], "moves by -4 bytes. Only whole elements of an array are supported")

    def test_form2_indexed_stores_and_refusals(self):
        s64 = "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) (v : U64 @ x2) returns void"
        s64i = "memory (d : rwArray U64 @ x0 length n) (n : I32 @ x1) (v : U64 @ x2) returns void"
        s32u = "memory (d : rwArray U32 @ x0 length n) (n : U32 @ x1) (v : U32 @ x2) returns void"
        s16 = "memory (d : rwArray U16 @ x0 length n) (n : U64 @ x1) (v : U16 @ x2) returns void"
        s8 = "memory (d : rwArray U8 @ x0 length n) (n : U64 @ x1) (v : U8 @ x2) returns void"
        s8i = "memory (d : rwArray U8 @ x0 length n) (n : I32 @ x1) (v : U8 @ x2) returns void"
        # strReg 64-bit (lsl #3)
        t = ways(s64, [0xf8217802, RET])
        self.assertIn("store_d", t)
        self.assertIn("index_offset", t)
        w0 = heads(t)["way0"]
        self.assertIn("(in0 : x1.toNat < m.d.length)", w0)
        self.assertIn("d := (m.d.set x1.toNat x2)", w0)
        # strReg 64-bit (sxtw #3)
        t = ways(s64i, [0xf821d802, RET])
        self.assertIn("index_signed", t)
        self.assertIn("(in0 : (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat < m.d.length)", heads(t)["way0"])
        # strReg 32-bit (uxtw #2)
        t = ways(s32u, [0xb8215802, RET])
        self.assertIn("index_low", t)
        self.assertIn("(in0 : (BitVec.setWidth 64 (BitVec.setWidth 32 x1)).toNat < m.d.length)", heads(t)["way0"])
        self.assertIn("d := (m.d.set ((BitVec.setWidth 64 (BitVec.setWidth 32 x1)).toNat) (BitVec.setWidth 32 x2))", heads(t)["way0"])
        # strhReg (lsl #1)
        t = ways(s16, [0x78217802, RET])
        self.assertIn("data_h", t)
        self.assertIn("(in0 : x1.toNat < m.d.length)", heads(t)["way0"])
        self.assertIn("d := (m.d.set x1.toNat (BitVec.setWidth 16 x2))", heads(t)["way0"])
        # strbReg (opt=3, S=0 uses KitL1.rd64G) and strbReg (sxtw uses regOffsetG)
        t = ways(s8, [0x38216802, RET])
        self.assertIn("KitL1.rd64G 1", t)
        self.assertIn("data_b", t)
        self.assertIn("(in0 : x1.toNat < m.d.length)", heads(t)["way0"])
        t = ways(s8i, [0x3821c802, RET])
        self.assertIn("regOffsetG 1 6 0", t)
        self.assertIn("index_signed", t)
        # Refusals for indexed stores
        self.refused(SHORT, [0xf8217801, RET], "an index into the struct l")              # str x1, [x0, x1, lsl #3] on struct
        self.refused(s64, [0xf8214802, RET], "does not count whole elements of d")          # unscaled uxtw strReg on U64
        self.refused(s64i, [0xf821c802, RET], "does not count whole elements of d")         # unscaled sxtw strReg on U64
        self.refused(s64, [0xb8217802, RET], "4 bytes at a time from d, whose elements have 8")  # 32-bit strReg on U64
        self.refused(s64, [0xf821f802, RET], "this kind of index register")                 # sxtx (opt=7)
        # strReg, strhReg and strbReg with the zero register
        t_z64 = ways(s64, [0xf821781f, RET])                                               # str xzr, [x0, x1, lsl #3]
        self.assertIn("(Sail.BitVec.castWidth_eq _).trans rfl", t_z64)
        self.assertIn("d := (m.d.set x1.toNat (0#64))", heads(t_z64)["way0"])
        t_z16 = ways(s16, [0x7821781f, RET])                                               # strh wzr, [x0, x1, lsl #1]
        self.assertIn("(Sail.BitVec.castWidth_eq _).trans rfl", t_z16)
        self.assertIn("d := (m.d.set x1.toNat (0#16))", heads(t_z16)["way0"])
        t_z8 = ways(s8, [0x3821681f, RET])                                                # strb wzr, [x0, x1]: the rule for extended indices
        self.assertIn("(Sail.BitVec.castWidth_eq _).trans rfl", t_z8)
        self.assertIn("regOffsetG 1 3 0", t_z8)
        self.assertIn("d := (m.d.set x1.toNat (0#8))", heads(t_z8)["way0"])

    def test_elements_that_a_proof_mentions_very_often_get_names(self):
        named, many = memory_ways.named_loads, memory_ways.MANY
        head = "theorem way0 (x1 x2 : Nat) (in5 : x1 < 3) :\n    a (m.d[x1]) := by\n  intro t here\n"
        plain, proved = "m.d[x1]", "m.d[x2]'(by have h := in5; simp; omega)"
        def proof(n, *parts):
            return "".join(f"  use {p}\n" for p in parts for _ in range(n))
        half = many // 2
        self.assertEqual(head + f"  let load0 := {plain}\n  let load1 := {proved}\n" + proof(half, "load0", "load1"), named(head + proof(half, plain, proved)))
        few = head + proof(half, plain) + proof(half - 1, proved)
        self.assertEqual(few, named(few))
        # These get no name: an index that only the proof knows, and a proof of the bound that the pattern reads only in part.
        for other in ("m.d[v3]", "m.d[x1]'(f (g x1))"):
            self.assertEqual(head + proof(many, other), named(head + proof(many, other)))
            mixed = named(head + proof(many, plain, other))
            self.assertIn(f"  use {other}\n", mixed)
            self.assertIn("  use load0\n", mixed)
        # The names are taken already.
        taken = head + "  have load0 := here\n" + proof(many, plain)
        self.assertEqual(taken, named(taken))

    def test_the_upper_half_of_a_product_has_a_name(self):
        # Its type has a computed width, and Lean finds no + for it.
        source = "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) (v : U64 @ x2) returns void"
        t = ways(source, [0x9bc17c43, 0x8b020063, 0xf9000003, RET])                       # umulh x3, x2, x1; add x3, x3, x2; str x3, [x0]
        self.assertEqual(1, t.count("def high64 (x y : BitVec 64) : BitVec 64 := ArmFull.Functions.integer_subrange "))
        self.assertEqual(1, t.count("integer_subrange"))
        self.assertIn("(high64 (x2) (x1))", heads(t)["way0"])
        self.assertNotIn("high64", ways(source, [0x8b020023, 0xf9000003, RET]))           # add x3, x1, x2; str x3, [x0]
        # A factor can hold such a product, too: umulh x3, x2, x1; add x3, x3, x2; umulh x3, x3, x1; str x3, [x0]
        t = ways(source, [0x9bc17c43, 0x8b020063, 0x9bc17c63, 0xf9000003, RET])
        self.assertEqual(1, t.count("integer_subrange"))
        self.assertIn("(high64 (((high64 (x2) (x1)) + x2)) (x1))", heads(t)["way0"])
        # Only this form is replaced: other bits, or factors that are not both toNat of a register, stay.
        for other in ("ArmFull.Functions.integer_subrange ((BitVec.toNat x : Int) * (BitVec.toNat y : Int)) 63 0",
                      "ArmFull.Functions.integer_subrange ((BitVec.toInt x : Int) * (BitVec.toInt y : Int)) 127 64",
                      "ArmFull.Functions.integer_subrange ((BitVec.toNat x : Int) + (BitVec.toNat y : Int)) 127 64"):
            self.assertEqual(other, memory.high_products(other))

    def test_form3_signed_loads_and_refusals(self):
        # Fixed-offset signed loads from struct fields (including ldrsw x2, [x0, #24], previously refused).
        Z = "struct Z size 16 align 8 [fb : U8 @ 0, fh : U16 @ 2, fw : U32 @ 4, fx : U64 @ 8]\n"
        zx = Z + "memory (z : roStruct Z @ x0) returns U64 @ x0"
        zw = Z + "memory (z : roStruct Z @ x0) returns U32 @ x0"
        # ldrsw x0, [x0, #24] on Log (cap : U32 @ 24)
        log_ret = LOG + "memory (l : roStruct Log @ x0) returns U64 @ x0"
        t = ways(log_ret, [0xb9801800, RET])
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 64 m.l.cap)", heads(t)["way0"])
        # ldrsh into X (64-bit sign extend) and into W (32-bit sign extend)
        t = ways(zx, [0x79800400, RET])
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 64 m.z.fh)", heads(t)["way0"])
        t = ways(zw, [0x79c00400, RET])
        self.assertIn("Transfer.loadSW _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 32 m.z.fh)", heads(t)["way0"])
        # ldrsb into X and into W
        t = ways(zx, [0x39800000, RET])
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 64 m.z.fb)", heads(t)["way0"])
        t = ways(zw, [0x39c00000, RET])
        self.assertIn("Transfer.loadSW _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 32 m.z.fb)", heads(t)["way0"])
        # Array items: ldrswReg, ldrswPost, ldursw (Form 1 + Form 3), ldrshReg (X and W), ldrsbReg (W opt=3 uses regOffsetG, X sxtw)
        a32 = "memory (a : roArray U32 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        a32u = "memory (a : roArray U32 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
        a16x = "memory (a : roArray U16 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        a16w = "memory (a : roArray U16 @ x0 length n) (n : U64 @ x1) returns U32 @ x0"
        a8w = "memory (a : roArray U8 @ x0 length n) (n : U64 @ x1) returns U32 @ x0"
        a8x = "memory (a : roArray U8 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        t = ways(a32u, [0xb8a17800, RET])  # ldrsw x0, [x0, x1, lsl #2]
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("regOffsetG 1 3 2", t)
        self.assertIn("result : r = (BitVec.signExtend 64 (m.a[x1.toNat]))", heads(t)["way0"])
        t = ways(a32, [0xb8804402, 0xaa0203e0, RET])  # ldrsw x2, [x0], #4; mov x0, x2; ret
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 64 (m.a[0]))", heads(t)["way0"])
        t = ways(a32, [0x8b21c802, 0xb89fc040, RET])  # add x2, x0, w1, sxtw #2; ldursw x0, [x2, #-4]; ret
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("itemAt_add_neg_eq", t)
        self.assertIn("1 ≤ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat ∧ (BitVec.signExtend 64 (BitVec.setWidth 32 x1)).toNat - 1 < m.a.length", heads(t)["way0"])
        t = ways(a16x, [0x78a1d800, RET])  # ldrsh x0, [x0, w1, sxtw #1]
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("index_signed", t)
        t = ways(a16w, [0x78e17800, RET])  # ldrsh w0, [x0, x1, lsl #1]
        self.assertIn("Transfer.loadSW _ (by decide)", t)
        self.assertIn("result : r = (BitVec.signExtend 32 (m.a[x1.toNat]))", heads(t)["way0"])
        t = ways(a8w, [0x38e16800, RET])   # ldrsb w0, [x0, x1] (opt=3, S=0 — MUST use regOffsetG, not KitL1.rd64G)
        self.assertIn("regOffsetG 1 3 0", t)
        self.assertNotIn("KitL1.rd64G 1", t)
        self.assertIn("Transfer.loadSW _ (by decide)", t)
        t = ways(a8x, [0x38a1c800, RET])   # ldrsb x0, [x0, w1, sxtw]
        self.assertIn("Transfer.loadSX _ (by decide)", t)
        self.assertIn("index_signed", t)
        # Refusals for signed loads
        self.refused(a32u, [0xb8a1f800, RET], "this kind of index register")               # ldrswReg sxtx (opt=7)
        a64 = "memory (a : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
        self.refused(a64, [0xb8a17800, RET], "4 bytes at a time from a, whose elements have 8")
        self.refused(zx, [0xb9800000, RET], "not one field")                               # ldrsw x0, [x0, #0] across fb/fh
        self.refused(a32, [0xb89fcc02, 0xaa0203e0, RET], "unsupported or ambiguous walker form")  # ldrswPre does not decode

    def test_byte_counter_index_and_refusals(self):
        l64 = "memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) (off : U64 @ x2) returns U64 @ x0"
        s64 = "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) (off : U64 @ x2) (v : U64 @ x3) returns void"
        l32 = "memory (d : roArray U32 @ x0 length n) (n : U64 @ x1) (off : U64 @ x2) returns U32 @ x0"
        s16 = "memory (d : rwArray U16 @ x0 length n) (n : U64 @ x1) (off : U64 @ x2) (v : U16 @ x3) returns void"
        # Load at i = 0: ldr x0, [x0, x2]; ret
        t = ways(l64, [0xf8626800, RET])
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryItems", t)
        self.assertIn("itemAt_add_bytes", t)
        w0 = heads(t)["way0"]
        self.assertIn("(in0 : 8 ∣ x2.toNat ∧ x2.toNat / 8 < m.d.length)", w0)
        self.assertIn("(result : r = (m.d[x2.toNat / 8]))", w0)
        # Store at i = 0: str x3, [x0, x2]; ret
        t = ways(s64, [0xf8226803, RET])
        self.assertIn("itemAt_add_bytes", t)
        w0 = heads(t)["way0"]
        self.assertIn("(in0 : 8 ∣ x2.toNat ∧ x2.toNat / 8 < m.d.length)", w0)
        self.assertIn("d := (m.d.set (x2.toNat / 8) x3)", w0)
        # Load with moved start i > 0: add x0, x0, #8; ldr x0, [x0, x2]; ret
        t = ways(l64, [0x91002000, 0xf8626800, RET])
        w0 = heads(t)["way0"]
        self.assertIn("(in1 : 8 ∣ x2.toNat ∧ 1 + x2.toNat / 8 < m.d.length)", w0)
        self.assertIn("(result : r = (m.d[1 + x2.toNat / 8]))", w0)
        # Store with moved start (position field m.l.next): ldr x2, [x0, #16]; str x1, [x2, x1]; ret
        t = ways(SHORT, [0xf9400802, 0xf8216841, RET])
        w0 = heads(t)["way0"]
        self.assertIn("(in1 : 8 ∣ x1.toNat ∧ m.l.next + x1.toNat / 8 < m.d.length)", w0)
        self.assertIn("d := (m.d.set (m.l.next + x1.toNat / 8) x1)", w0)
        # Other element sizes > 1: U32 load (ldr w0, [x0, x2]) and U16 store (strh w3, [x0, x2])
        t = ways(l32, [0xb8626800, RET])
        w0 = heads(t)["way0"]
        self.assertIn("(in0 : 4 ∣ x2.toNat ∧ x2.toNat / 4 < m.d.length)", w0)
        self.assertIn("(result : r = (m.d[x2.toNat / 4]))", w0)
        t = ways(s16, [0x78226803, RET])
        w0 = heads(t)["way0"]
        self.assertIn("(in0 : 2 ∣ x2.toNat ∧ x2.toNat / 2 < m.d.length)", w0)
        self.assertIn("d := (m.d.set (x2.toNat / 2) (BitVec.setWidth 16 x3))", w0)
        # Refusals that stay:
        # 1. 32-bit index registers (uxtw and sxtw) for both load and store
        self.refused(l64, [0xf8624800, RET], "does not count whole elements of d")  # ldr x0, [x0, w2, uxtw]
        self.refused(l64, [0xf862c800, RET], "does not count whole elements of d")  # ldr x0, [x0, w2, sxtw]
        self.refused(s64, [0xf8224803, RET], "does not count whole elements of d")  # str x3, [x0, w2, uxtw]
        self.refused(s64, [0xf822c803, RET], "does not count whole elements of d")  # str x3, [x0, w2, sxtw]
        # 2. Element of another size (4 bytes from U64 array, 8 bytes from U32 array)
        self.refused(l64, [0xb8626800, RET], "4 bytes at a time from d, whose elements have 8")
        self.refused(s64, [0xb8226803, RET], "4 bytes at a time from d, whose elements have 8")
        self.refused(l32, [0xf8626800, RET], "8 bytes at a time from d, whose elements have 4")
        # 3. Index into a struct
        self.refused(SHORT, [0xf8616802, RET], "an index into the struct l")        # ldr x2, [x0, x1] on struct
        self.refused(SHORT, [0xf8216801, RET], "an index into the struct l")        # str x1, [x0, x1] on struct

    def test_products_without_the_words_of_the_machine(self):
        """udiv x3, x1, x2; msub x3, x3, x2, x1; and x3, x3, #0xff; str x3, [x0]; ret"""
        def said_of(text):      # Without the one proof step that goes from the machine's form to the plain one.
            lines = text.split("end Products")[1].split("\n")
            steps = [x for x in lines if "(show mulVal (" in x]
            self.assertEqual(len(steps), 1)
            return "\n".join(x for x in lines if x not in steps)
        source = "struct S size 8 align 8 [v : U64 @ 0]\nmemory (l : rwStruct S @ x0) (a : U64 @ x1) (b : U64 @ x2) returns void"
        text = ways(source, (0x9AC20823, 0x9B028463, 0x92401C63, 0xF9000003, RET))
        self.assertIn("(x1 - (x1 / x2) * x2)", text)
        self.assertNotIn("integer_subrange", said_of(text))
        self.assertIn("Products.msub64", text)
        for word, said in ((0x9BA20C23, "BitVec.setWidth 64 (BitVec.setWidth 32 x1) * BitVec.setWidth 64 (BitVec.setWidth 32 x2)"), (0x9B220C23, "BitVec.signExtend 64 "),
                           (0x1B020C23, "BitVec.setWidth 64 ("), (0x1B028C23, "BitVec.setWidth 64 (")):
            text = ways(source.replace("(b : U64 @ x2)", "(b : U64 @ x2) (c : U64 @ x3)"), (word, 0xF9000003, RET))
            self.assertIn(said, text)
            self.assertNotIn("integer_subrange", said_of(text))

    def test_only_an_array_that_may_be_read_has_places_in_front_and_byte_counters(self):
        out = "memory (a : outArray U64 @ x0 length 4) (n : U64 @ x1) (x : U64 @ x2) returns void"
        self.refused(out, [0xF81F8402, RET], "moves by -8 bytes", "that may be read")               # str x2, [x0], #-8
        self.refused(out, [0xF81F8002, RET], "an address in front of the one in the register")      # stur x2, [x0, #-8]
        self.refused(out, [0xF8216802, RET], "does not count whole elements of a")                  # str x2, [x0, x1]
        self.refused(out, [0xD1002003, 0xF9000462, RET], "The memory line names nothing at this address")       # sub x3, x0, #8; str x2, [x3, #8]
        source = "memory (pos : U64 @ x1) returns U32 @ x0 constants one : U32 length 4"

        def text(words):
            with tempfile.TemporaryDirectory() as d:
                elf = pathlib.Path(d) / "f.elf"
                elf.write_bytes(program({"f": words}))
                w = memory.Writer("f", memory.read(source), source, "R")
                w.bytes = {"one": (PC // 4096 * 4096 + 0x200, (1, 0, 0, 0) * 4)}
                return w.text(memory_ways.maker(elf, "f", []))

        # and x1, x1, #3; adrp x2, .; add x2, x2, #0x200; then
        start = [0x92400421, 0x90000002, 0x91080042]
        self.assertIn("(one (x1 &&& 3#64).toNat)", text([*start, 0xB8617840, RET]))                 # ldr w0, [x2, x1, lsl #2]
        with self.assertRaisesRegex(Exception, "a load that keeps the sign, from one, a constant"):
            text([*start, 0xB8A17840, RET])                                                         # ldrsw x0, [x2, x1, lsl #2]
        with self.assertRaisesRegex(Exception, "does not count whole elements of one"):
            text([*start, 0xB8616840, RET])                                                         # ldr w0, [x2, x1]
        with self.assertRaisesRegex(Exception, "an address in front of the one in the register"):
            text([*start, 0x8B010842, 0xB85FC040, RET])                                             # add x2, x2, x1, lsl #2; ldur w0, [x2, #-4]


COUNT = "struct Count size 12 align 4 [n : U32 @ 0, last : U32 @ 4, id : U32 @ 8]\nmemory (c : rwStruct Count @ x0%s) returns void"
# zero_count: str wzr, [x0]; str wzr, [x0, #4]; ret. reset_count: stp x29, x30, [sp, #-16]!; mov x29, sp; bl zero_count; ldp x29, x30, [sp], #16; ret
CALL = {"zero_count": (0xB900001F, 0xB900041F, RET), "reset_count": (0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET)}


def caller(source, words=CALL, callee=COUNT % "", cuts=()):
    with tempfile.TemporaryDirectory() as d:
        elf, out = pathlib.Path(d) / "f.elf", pathlib.Path(d)
        elf.write_bytes(laid(words))
        for name in words:
            if name != "reset_count":
                place = out / "OpenDoor" / name
                place.mkdir(parents=True)
                (place / "Memory.lean").write_text(memory.Writer(name, memory.read(callee), callee, memory.RULES).text(), encoding="utf-8")
        m = memory.read(source)
        return memory.Writer("reset_count", m, source, memory.RULES).text(memory_ways.maker(elf, "reset_count", list(cuts), out, m.calls))


class CallTests(unittest.TestCase):
    GOOD = COUNT % "" + "\n  stack 16 calls zero_count"

    def refused(self, source, part, **more):
        with self.assertRaises((Exception, SystemExit)) as stop:
            caller(source, **more)
        self.assertIn(part, str(stop.exception))

    def test_the_author_sees_values_and_the_model_of_the_callee(self):
        text = caller(self.GOOD)
        call = " ".join(re.search(r"theorem call2 .*?:= by$", text, re.S | re.M)[0].split())
        self.assertIn("(callee : OpenDoor.zero_count.Claim f)", call)
        self.assertIn("(next : From3 plan E s m0 r { m with c := { n := (f (", call)
        for word in ("t.g", "below", "Block.base"):
            self.assertNotIn(word, call + heads(text)["way0"] + heads(text)["way1"])
        self.assertIn("Works code [OpenDoor.zero_count.code] blocks arrays [] [] false 18 (.void) [] allowed (fun _ _ _ => 16) none", text)

    def test_fields_are_matched_by_their_place(self):
        text = caller(self.GOOD.replace("last : U32 @ 4, id : U32 @ 8", "id : U32 @ 4, last : U32 @ 8"))
        self.assertIn("n := m.c.n, last := m.c.id, id := m.c.last", text)

    def test_a_wrong_description_is_refused(self):
        self.refused(self.GOOD.replace("stack 16", "stack 0"), "stack")
        for n in (8, 1048592):
            self.refused(self.GOOD.replace("stack 16", f"stack {n}"), f"stack {n}: the number must be a multiple of 16, from 16 to 1048576")
        self.refused(self.GOOD.replace("size 12", "size 16"), "Write the same struct line")
        self.refused(self.GOOD.replace("U32 @ 8]", "U16 @ 8]"), "Write the same struct line")
        self.refused(COUNT % "", "write `stack N calls NAME`")
        # The callee writes what the caller only reads.
        words = {**CALL, "reset_count": (*CALL["reset_count"][:3], 0xAA1F03E0, *CALL["reset_count"][3:])}           # mov x0, xzr
        self.refused(self.GOOD.replace("rwStruct", "roStruct").replace("void", "U64 @ x0"), "Then this function writes it, too: rwStruct", words=words)

    def test_two_calls_and_a_store_between_them(self):
        # stp x29, x30, [sp, #-32]!; mov x29, sp; str x19, [sp, #16]; mov x19, x0; bl zero_count; str wzr, [x19, #8]; mov x0, x19; bl other; ...
        words = {"zero_count": CALL["zero_count"], "other": CALL["zero_count"], "reset_count": (
            0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0xAA0003F3, ("bl", "zero_count"), 0xB9000A7F, 0xAA1303E0, ("bl", "other"), 0xF9400BF3, 0xA8C27BFD, RET)}
        text = caller(COUNT % "" + "\n  stack 32 calls zero_count, other", words=words)
        # Each callee gets the claim about its own code alone, not the rest of the list. Both forms were wrong once and red only in Lean.
        self.assertRegex(text, r"\(f := OpenDoor\.zero_count\.code\).* from c\.callees\.1\) \(by decide\)")
        self.assertRegex(text, r"\(f := OpenDoor\.other\.code\).* from c\.callees\.2\) \(by decide\)")
        # A store beside the own stack names the bytes that it writes: with holes Lean finds no solution.
        self.assertIn("Now.apartStack", text)
        self.assertNotIn("ofPatch _ _ _ _", text)
        self.assertRegex(caller(self.GOOD), r" slots c\.l c\.good c\.det c\.callees \(by decide\)")

    def test_a_callee_gets_an_array_in_a_register(self):
        # cbz x1, ret; str xzr, [x0]; ret
        words = {"zero_count": (0xB4000041, 0xF900001F, RET), "reset_count": CALL["reset_count"]}
        rows = "memory (a : %sArray U64 @ x0 length n) (n : U64 @ x1) returns void"
        text = caller(rows % "rw" + "\n  stack 16 calls zero_count", words, rows % "rw")
        call = " ".join(re.search(r"theorem call2 .*?:= by$", text, re.S | re.M)[0].split())
        self.assertIn("(len_a : (x1).toNat = m.a.length)", call)
        self.assertIn("{ m with a := (f ({ a := m.a } : OpenDoor.zero_count.Mem) x1)", call)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryCallRows", text)
        self.assertIn("theorem prove_at", text)
        zero = {**words, "reset_count": (*CALL["reset_count"][:3], 0xAA1F03E0, *CALL["reset_count"][3:])}                  # mov x0, xzr
        self.refused((rows % "ro").replace("void", "U64 @ x0") + "\n  stack 16 calls zero_count",
                     "writes its a, which is a here. Then this function writes it, too: rwArray", words=zero, callee=rows % "rw")
        self.refused((rows % "rw").replace("U64 @ x0", "U32 @ x0") + "\n  stack 16 calls zero_count", "has elements of 4 here", words=words, callee=rows % "rw")
        # add x0, x0, #8 in front of the call: a part of the array
        part = {**words, "reset_count": (*CALL["reset_count"][:2], 0x91002000, *CALL["reset_count"][2:])}
        self.refused(rows % "rw" + "\n  stack 16 calls zero_count", "not a part of one", words=part, callee=rows % "rw")

    def test_a_condition_on_an_argument_reaches_the_proof(self):
        # str xzr, [x0, x1, lsl #3]; ret. `prove` gives x1 a new name, so the condition on it was out of reach.
        row = "memory (d : rwArray U64 @ x0 length 4) (idx : %s @ x1) returns void"
        words = (0xF821781F, RET)
        text = ways(row % "U64" + "\n  requires idx.toNat < 4", words)
        self.assertIn("theorem Ctx.required (c : Ctx plan E s m0) : (let m := m0; let idx := s.regs.gpr[1]; idx.toNat < 4) := by", text)
        self.assertIn("rw [arg_64 s 1 (by decide)] at h", text)
        self.assertIn("From0 plan E s m0 (model m0 s.regs.gpr[1]) m0 s.regs.gpr[1]) : Claim model", text[text.index("theorem prove_at"):])
        text = ways(row % "U32" + "\n  requires idx.toNat < 4", (0xF821581F, RET))
        self.assertIn("let idx := BitVec.setWidth 32 s.regs.gpr[1]; idx.toNat < 4)", text)
        # Without a condition on an argument nothing changes.
        for rest in ("", "\n  requires m.d.length = 4"):
            text = ways(row % "U64" + rest, words)
            self.assertNotIn("prove_at", text)
            self.assertNotIn("Ctx.required", text)

    def test_a_callee_gets_an_array_behind_a_field(self):
        # mov x1, x0; ldr x0, [x0, #8]; cbz x0, ret; ldr x0, [x1]; ldr x0, [x0]; ret
        words = {"zero_count": (0xAA0003E1, 0xF9400400, 0xB4000060, 0xF9400020, 0xF9400000, RET), "reset_count": CALL["reset_count"]}
        line = "struct Row size 16 align 8 [data : U64 @ 0, len : U64 @ 8]\nmemory (v : roStruct Row @ x0) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        text = caller(line + "\n  stack 16 calls zero_count", words, line)
        call = " ".join(re.search(r"theorem call2 .*?:= by$", text, re.S | re.M)[0].split())
        self.assertIn("(ptr_d : m.v.data = m0.v.data := by rfl) (len_d : m.v.len = m0.v.len := by rfl)", call)
        self.assertIn("(f ({ v := { data := m.v.data, len := m.v.len }, d := m.d } : OpenDoor.zero_count.Mem))", call)
        self.assertNotIn("prove_at", text)
        bare = line.replace(" (d : roArray U64 @ v.data length v.len)", "")
        self.refused(bare + "\n  stack 16 calls zero_count", "The memory line names no array behind v.data", words=words, callee=line)

    def test_a_struct_that_may_be_null_goes_to_a_callee_that_writes_it(self):
        # Both forms were wrong once and red only in Lean: `rfl` alone does not see that the areas are the same as before the call.
        words = {**CALL, "reset_count": (0xB4000040, 0x17FFFFFC, RET)}            # cbz x0, the ret; b zero_count; ret
        text = caller(COUNT % " or null" + " stack 0 calls zero_count", words)
        self.assertIn("(by simp only [objects, List.tail, List.map, there_c] <;> rfl) fun o ho => by", text)
        text = caller(COUNT % " or null" + " stack 16 calls zero_count", callee=COUNT % " or null")
        self.assertIn("by rw [Option.map_map]; exact (written_maybe ", text)
        self.assertIn("(by simp only [objects, List.tail, List.map, holds_c.2] <;> rfl) fun o ho => by", text)

    def test_jump_only(self):
        # Cases 1, 3, 4: B at instruction 0 to the three-word zero_count, no ordinary path, no From1.
        src = self.GOOD.replace("stack 16", "stack 0")
        text = caller(src, {**CALL, "reset_count": (0x17FFFFFD,)})
        self.assertIn("theorem jump0 ", text)
        self.assertNotIn("From1 ", text)
        self.assertIn("Now.jumpRows", text)
        self.assertIn("allowed (fun _ _ _ => 0) none", text)
        self.assertIn("w.regs._PC = E.ret", text)
        self.assertIn("low : E.ret.toNat < 2^55", text)
        self.assertIn("lr : s.regs.gpr[30] = E.ret", text)
        head = "import CertiFFI.Card.Entry.CallSafety.MemoryJump\n"
        self.assertIn(head, text)
        self.assertIn("stack 0 calls zero_count", memory.compared("reset_count", text)[0])
        with self.assertRaisesRegex(SystemExit, "is not what `memory` writes"):
            memory.compared("reset_count", text.replace(head, head + "import OpenDoor.other.Memory\n"))
        self.assertNotIn(head, caller(self.GOOD))
        # stack 0 without calls, position with stack 0 calls, jump without calls, and MemoryJump without calls are all refused.
        self.refused(COUNT % "" + "\n  stack 0", "stack 0: the number must be a multiple of 16, from 16 to")
        self.refused(SHORT + " stack 0 calls zero_count", "position")
        self.refused(COUNT % "", "write `stack N calls NAME`", words={**CALL, "reset_count": (0x17FFFFFD,)})
        plain = ways(COUNT % "", [RET])
        with self.assertRaisesRegex(SystemExit, "is not what `memory` writes"):
            memory.compared("reset_count", plain.replace(f"import {memory.RULES}\n", f"import {memory.RULES}\n{head}", 1))
        # Tail jump at instruction 0 to a callee with an array in a register also carries low/lr through prove_at.
        row = "memory (a : rwArray U64 @ x0 length n) (n : U64 @ x1) returns void"
        row_text = caller(row + " stack 0 calls zero_count", {"zero_count": (0xB4000041, 0xF900001F, RET), "reset_count": (0x17FFFFFD,)}, row)
        self.assertIn("theorem jump0 ", row_text)
        self.assertNotIn("From1 ", row_text)
        self.assertIn("theorem prove_at", row_text)
        self.assertIn("low, lr", row_text[row_text.index("theorem prove_at"):])

    def test_local_return_and_jump(self):
        # Case 2: one path returns locally, another jumps, both with stack 0 and with a frame (stack 16).
        text = caller(self.GOOD.replace("stack 16", "stack 0"), {**CALL, "reset_count": (0xB4000040, 0x17FFFFFC, RET)})
        self.assertIn("theorem jump1 ", text)
        self.assertIn("ofExit ", text)
        self.assertIn(".inl ⟨2, here'", text)
        self.assertIn(".inr stop", text)
        self.assertNotIn("def From2 ", text)
        # stack 16: cbz x0, +20 (to ret at 5); stp x29, x30, [sp, #-16]!; mov x29, sp; ldp x29, x30, [sp], #16; b zero_count; ret
        framed = {**CALL, "reset_count": (0xB40000A0, 0xA9BF7BFD, 0x910003FD, 0xA8C17BFD, 0x17FFFFF9, RET)}
        text16 = caller(self.GOOD, framed)
        self.assertIn("theorem jump4 ", text16)
        self.assertIn(".inl ⟨5, here'", text16)
        self.assertIn(".inr stop", text16)
        # Missing frame restoration on the local-return branch is still refused.
        bad_ret = {**CALL, "reset_count": (0xB4000040, 0x17FFFFFC, 0xA9BF7BFD, RET)}
        self.refused(self.GOOD, "at the return the stack pointer", words=bad_ret)

    def test_loop_with_jump_exit(self):
        # Case 5: internal loop backedge stays a segment, external B becomes a terminal jump; conditional external branch is refused.
        # 0: cbnz x1, +8 (to 2); 1: b zero_count; 2: sub x1, x1, #1; 3: b 0 (-12)
        loop_words = {**CALL, "reset_count": (0xB5000041, 0x17FFFFFC, 0xD1000421, 0x17FFFFFD)}
        src = COUNT % ") (n : U64 @ x1" + "\n  stack 0 calls zero_count"
        text = caller(src, loop_words)
        self.assertIn("theorem jump1 ", text)
        self.assertIn("def From0 ", text)
        self.assertIn("def From1 ", text)
        self.assertNotIn("def From2 ", text)
        self.assertIn("From0 plan E s m0 r m (x1 - 1#64)", text)
        # Loop starting at --cut 1: 0: add x1, x1, #1; 1: cbnz x1, +8 (to 3); 2: b zero_count; 3: sub x1, x1, #1; 4: b 1 (-12)
        cut_words = {**CALL, "reset_count": (0x91000421, 0xB5000041, 0x17FFFFFB, 0xD1000421, 0x17FFFFFD)}
        cut_text = caller(src, cut_words, cuts=(1,))
        self.assertIn("theorem jump2 ", cut_text)
        self.assertIn("def From1 ", cut_text)
        self.assertNotIn("def From3 ", cut_text)
        # Conditional branch directly into another function: cbz x0, -12 (to zero_count); ret
        self.refused(self.GOOD.replace("stack 16", "stack 0"), "a branch with a condition leads out of the function", words={**CALL, "reset_count": (0xB4FFFFA0, RET)})

    def test_restoration_before_a_jump(self):
        # Cases 8 and 9: SP, stack budget, and x18..x30 restoration before a jump, for both stack 0 and stack > 0.
        zero = self.GOOD.replace("stack 16", "stack 0")
        for r in (18, 19, 20, 29, 30):
            self.refused(zero, f"x{r} is not what it was", words={**CALL, "reset_count": (0xAA0003E0 + r, 0x17FFFFFC)})
            self.refused(self.GOOD, f"x{r} is not what it was", words={**CALL, "reset_count": (0xAA0003E0 + r, 0x17FFFFFC)})
        self.refused(zero, "stack 0", words={**CALL, "reset_count": (0xA9BF7BFD, 0x17FFFFFC)})
        self.refused(zero, "uses 16 bytes of its own stack here, and the description says stack 0", words={**CALL, "reset_count": (0xD10043FF, 0x17FFFFFC)})
        self.refused(self.GOOD, "stack pointer", words={**CALL, "reset_count": (0xA9BF7BFD, 0x17FFFFFC)})
        self.refused(self.GOOD, "stack pointer", words={**CALL, "reset_count": (0xD10043FF, 0x17FFFFFC)})
        # Saved x19 modified and not reloaded before jump, even though x29/x30/SP are restored.
        miss19 = {**CALL, "reset_count": (0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0xAA0003F3, 0xA8C27BFD, 0x17FFFFF8)}
        self.refused(self.GOOD.replace("stack 16", "stack 32"), "x19 is not what it was", words=miss19)
        self.refused(zero, "needs 16 bytes", words={**CALL, "reset_count": (0x17FFFFFD,)}, callee=COUNT % "" + " stack 16")
        self.refused(self.GOOD, "needs 32 bytes", words={**CALL, "reset_count": (0x17FFFFFD,)}, callee=COUNT % "" + " stack 32")
        self.refused(zero, "BL")
        # Caller gives back its 16-byte frame before jumping, so a callee needing 16 bytes fits inside stack 16.
        words = {**CALL, "reset_count": (0xA9BF7BFD, 0xA8C17BFD, 0x17FFFFFB)}
        text = caller(self.GOOD, words, callee=COUNT % "" + " stack 16")
        self.assertIn("theorem jump2 ", text)
        self.assertIn("(most := 16)", text)

    def test_jump_return_bits(self):
        # Case 6: result width is directional (wider callee accepted & projected; narrower, wrong register, or void refused).
        words32 = {"zero_count": (0xB9400000, RET), "reset_count": (0x17FFFFFE,)}
        words64 = {"zero_count": (0xF9400000, RET), "reset_count": (0x17FFFFFE,)}
        small = (COUNT % "").replace("rwStruct", "roStruct").replace("void", "U32 @ x0")
        wide = small.replace("U32 @ x0", "U64 @ x0")
        self.refused(wide + " stack 0 calls zero_count", "at least 64 bits", words=words32, callee=small)
        self.refused((COUNT % "").replace("void", "U32 @ x0") + " stack 0 calls zero_count", "at least 32 bits", words={**CALL, "reset_count": (0x17FFFFFD,)}, callee=COUNT % "")
        self.refused(small + " stack 0 calls zero_count", "at least 32 bits in x0",
                     words={"zero_count": (0xB9400001, RET), "reset_count": (0x17FFFFFE,)}, callee=small.replace("returns U32 @ x0", "returns U32 @ x1"))
        narrow = caller(small.replace("U32 @ x0", "U16 @ x0") + " stack 0 calls zero_count", words32, small)
        self.assertIn("result : r = (BitVec.setWidth 16", narrow)
        self.assertIn("BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)", narrow)
        down = caller(small + " stack 0 calls zero_count", words64, wide)
        self.assertIn("result : r = (BitVec.setWidth 32", down)
        self.assertIn("BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)", down)
        # Void caller jumping to a value-returning callee that writes a struct is accepted.
        rw_val = (COUNT % "").replace("void", "U32 @ x0")
        void_ok = caller(COUNT % "" + " stack 0 calls zero_count", words32, rw_val)
        self.assertIn("theorem jump0 ", void_ok)

    def test_jump_fewer_arguments(self):
        # Case 7: callee takes fewer arguments; omitted caller structs and arrays are preserved by rest.same.
        ro_callee = (COUNT % "").replace("rwStruct", "roStruct").replace("void", "U32 @ x0")
        words = {"zero_count": (0xB9400000, RET), "reset_count": (0x17FFFFFE,)}
        some_src = (
            "struct Count size 12 align 4 [n : U32 @ 0, last : U32 @ 4, id : U32 @ 8]\n"
            "memory (c : roStruct Count @ x0) (other : rwStruct Count @ x1) (a : rwArray U64 @ x2 length len) (len : U64 @ x3) returns U32 @ x0\n"
            "  stack 0 calls zero_count"
        )
        text = caller(some_src, words, ro_callee)
        self.assertIn("theorem jump0 ", text)
        self.assertIn("have holds_other := rest.same 1 _ rfl rfl rfl", text)
        self.assertIn("have holds_a := rest.same 2 _ rfl rfl rfl", text)
        self.assertIn("{ other := m.other, a := m.a }", text)
        self.assertIn("(same_c : m.c = m0.c := by rfl)", text)
        all_src = some_src.replace("roStruct Count @ x0", "rwStruct Count @ x0").replace("returns U32 @ x0", "returns void")
        text_all = caller(all_src, {**CALL, "reset_count": (0x17FFFFFD,)}, COUNT % "")
        self.assertIn("have holds_other := rest.same 1 _ rfl rfl rfl", text_all)
        self.assertIn("have holds_a := rest.same 2 _ rfl rfl rfl", text_all)

    def test_same_callee_called_and_jumped(self):
        # Case 10: the same callee reached by both BL and B works with a frame and is refused with stack 0.
        # stp x29, x30, [sp, #-32]!; mov x29, sp; str x19, [sp, #16]; mov x19, x0; bl zero_count; mov x0, x19; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; b zero_count
        seq = {**CALL, "reset_count": (
            0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0xAA0003F3, ("bl", "zero_count"),
            0xAA1303E0, 0xF9400BF3, 0xA8C27BFD, 0x17FFFFF5,
        )}
        text = caller(COUNT % "" + "\n  stack 32 calls zero_count", seq)
        self.assertIn("theorem call4 ", text)
        self.assertIn("theorem jump8 ", text)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryJump\n", text)
        self.assertNotIn("import CertiFFI.Card.Entry.CallSafety.MemoryCall\n", text)
        self.assertIn("stack 32 calls zero_count", memory.compared("reset_count", text)[0])
        self.refused(COUNT % "" + "\n  stack 0 calls zero_count", "not BL", words=seq)
        # Branch: one way uses BL + local RET, the other skips frame setup and tail-jumps to the same callee.
        branch = {**CALL, "reset_count": (
            0xB40000C1, 0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET, 0x17FFFFF7,
        )}
        btext = caller(COUNT % ") (flag : U64 @ x1" + "\n  stack 16 calls zero_count", branch)
        self.assertIn("theorem call3 ", btext)
        self.assertIn("theorem jump6 ", btext)
        self.assertIn(".inl ⟨5, here'", btext)
        self.assertIn(".inr stop", btext)

    def test_example_same_instruction_count(self):
        # memory_example distinguishes same-length functions by differing words and stops on identical code.
        from tools.open_door import memory_example
        from walk_gen.safety import linked
        ro = (COUNT % "").replace("rwStruct", "roStruct").replace("void", "U32 @ x0")
        src = ro + " stack 0 calls g"
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "f.elf"
            elf.write_bytes(laid({"g": (0xB9400000, RET), "f": (0x17FFFFFE, RET)}))
            w = memory.Writer("f", memory.read(src), src, memory.RULES)
            w.text()
            img = linked.load_image(elf, ["g", "f"], frozenset())
            same_ex = memory_example.write(w, img["f"], {}, others=[("g", img["g"])])
            self.assertIn("if t.count = 2 ∧ t.words 0 = 0x17fffffe then code.pc else OpenDoor.g.code.pc", same_ex)
            elf.write_bytes(laid({"g": (0xB9400000, RET), "f": (0xB9400000, RET)}))
            img = linked.load_image(elf, ["g", "f"], frozenset())
            with self.assertRaisesRegex(SystemExit, "identical instructions"):
                memory_example.write(w, img["f"], {}, others=[("g", img["g"])])

    def test_check_knows_the_file_of_a_caller(self):
        # `check` compares Memory.lean with what `memory` writes, also if a called function gets arrays (one import more)
        words = {"zero_count": (0xB4000041, 0xF900001F, RET), "reset_count": CALL["reset_count"]}
        row = "memory (a : rwArray U64 @ x0 length n) (n : U64 @ x1) returns void"
        for text, module in ((caller(row + "\n  stack 16 calls zero_count", words, row), "MemoryCallRows"), (caller(self.GOOD), "MemoryCall")):
            line = f"import CertiFFI.Card.Entry.CallSafety.{module}\n"
            self.assertIn(line, text)
            self.assertIn("stack 16 calls zero_count", memory.compared("reset_count", text)[0])
            for other in ("", line + "import CertiFFI.Card.Entry.CallSafety.Works\n", "import CertiFFI.Card.Entry.CallSafety.MemoryValues\n", "import OpenDoor.other.Memory\n"):
                with self.assertRaisesRegex(SystemExit, "is not what `memory` writes"):
                    memory.compared("reset_count", text.replace(line, other))
            with self.assertRaisesRegex(SystemExit, "is not what `memory` writes"):
                memory.compared("reset_count", text.replace("  Works code", "  True ∨ Works code"))

    def test_an_index_of_32_bits(self):
        # ldr x0, [x0, w1, sxtw #3]; ret, and the same with uxtw
        line = "memory (d : roArray U64 @ x0 length 4) (n : U32 @ x1) returns U64 @ x0"
        for word, rule, index in ((0xF861D800, "index_signed", "(BitVec.signExtend 64 (BitVec.setWidth 32 x1))"),
                                  (0xF8615800, "index_low", "(BitVec.setWidth 64 (BitVec.setWidth 32 x1))")):
            text = caller(line, {"reset_count": (word, RET)})
            self.assertIn(rule, text)
            self.assertIn(f"{index}.toNat < m.d.length", text)

    def test_smaller_loads_with_an_index_register(self):
        # 32-bit ldr, ldrh, ldrb with sxtw and uxtw; ldrb with 64-bit index (plain and lsl #0)
        sx = "(BitVec.signExtend 64 (BitVec.setWidth 32 x1))"
        ux = "(BitVec.setWidth 64 (BitVec.setWidth 32 x1))"
        for ty, word, rule, index in (
            ("U32", 0xB861D800, "index_signed", sx),
            ("U32", 0xB8615800, "index_low", ux),
            ("U16", 0x7861D800, "index_signed", sx),
            ("U16", 0x78615800, "index_low", ux),
            ("U8", 0x3861C800, "index_signed", sx),
            ("U8", 0x38614800, "index_low", ux),
        ):
            line = f"memory (d : roArray {ty} @ x0 length 4) (n : U32 @ x1) returns {ty} @ x0"
            text = caller(line, {"reset_count": (word, RET)})
            self.assertIn(rule, text)
            self.assertIn(f"{index}.toNat < m.d.length", text)
        line8 = "memory (d : roArray U8 @ x0 length 4) (n : U64 @ x1) returns U8 @ x0"
        plain = caller(line8, {"reset_count": (0x38616800, RET)})
        self.assertIn("IsaWitness.Release.Export.KitL1.rd64G 1", plain)
        self.assertIn("IsaWitness.Release.Export.KitL1.rd64G", plain)
        self.assertIn("x1.toNat < m.d.length", plain)
        ext = caller(line8, {"reset_count": (0x38617800, RET)})
        self.assertIn("regOffsetG 1 3 0", ext)
        self.assertIn("index_offset", ext)

    def test_a_register_that_the_callee_may_change(self):
        # str w1, [x0, #8] behind the call: x0 and x1 are not kept
        words = {**CALL, "reset_count": (*CALL["reset_count"][:3], 0xB9000801, *CALL["reset_count"][3:])}
        self.refused(COUNT % ") (v : U32 @ x1" + "\n  stack 16 calls zero_count", "behind the call the function reads x", words=words)

    def test_a_saved_register_must_come_back(self):
        # str x19 is missing: mov x19, x0 in front of the call
        words = {**CALL, "reset_count": (*CALL["reset_count"][:2], 0xAA0003F3, *CALL["reset_count"][2:])}
        self.refused(self.GOOD, "at the return x19 is not what it was at the call", words=words)

    def test_a_callee_gets_an_array_behind_a_null_struct(self):
        vec = "struct Row size 16 align 8 [data : U64 @ 0, len : U64 @ 8]\n"
        box = "struct Box size 8 align 8 [v : U64 @ 0]\n"
        ro_null = vec + "memory (v : roStruct Row @ x0 or null) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        ro_nn = vec + "memory (v : roStruct Row @ x0) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        rw_null = vec + "memory (v : rwStruct Row @ x0 or null) (d : rwArray U64 @ v.data length v.len) returns U64 @ x0"
        get_first = (0xAA0003E1, 0xB40000C0, 0xF9400400, 0xB4000060, 0xF9400020, 0xF9400000, RET, 0xD2800000, RET)
        get_first_nn = (0xAA0003E1, 0xF9400400, 0xB4000060, 0xF9400020, 0xF9400000, RET)
        bump_first = (0xAA0003E1, 0xB4000100, 0xF9400400, 0xB40000A0, 0xF9400021, 0xF9400020, 0x91000400, 0xF9000020, RET, 0xD2800000, RET)
        # 1. Both or null, BL, nested or-null struct (box_first_plus).
        box_ro = box + vec + "memory (b : roStruct Box @ x0 or null) (v : roStruct Row @ b.v or null) (d : roArray U64 @ v.data length v.len) returns U64 @ x0\n  stack 16 calls zero_count"
        box_bl = (0xB4000100, 0xA9BF7BFD, 0x910003FD, 0xF9400000, ("bl", "zero_count"), 0x91000400, 0xA8C17BFD, RET, 0xD2800000, RET)
        t_box_bl = caller(box_ro, {"zero_count": get_first, "reset_count": box_bl}, ro_null)
        self.assertIn("theorem call4 ", t_box_bl)
        self.assertIn("Now.callRows", t_box_bl)
        self.assertIn("Hand.maybe", t_box_bl)
        self.assertIn("have start_d : OpenDoor.zero_count.dArray.place.address v = dArray.place.address s", t_box_bl)
        self.assertIn("have count_d : CountIs (.stored OpenDoor.zero_count.vBlock.place 8 8) v m.d.length", t_box_bl)
        self.assertIn("c.call.d_none h0", t_box_bl)
        self.assertIn("theorem Call.d_none_b ", t_box_bl)
        # What `check` tells the reader about it. The description has a line about calls, which `read` knows by its indent.
        with tempfile.TemporaryDirectory() as d:
            file = pathlib.Path(d) / "OpenDoor" / "reset_count" / "Memory.lean"
            file.parent.mkdir(parents=True)
            file.write_text(t_box_bl, encoding="utf-8")
            lines, _, more = check.described([file], "reset_count")
        self.assertIn("stack 16 calls zero_count", lines)
        self.assertEqual(1, len(more))
        self.assertIn("If one of b, v is NULL, d has no elements.", more[0])
        # 2. Both or null, tail jump, nested or-null struct (cbz x0, +8; ldr x0, [x0]; b zero_count; mov x0, #0; ret).
        box_j = (0xB4000060, 0xF9400000, 0x14000000 | (-(len(get_first) + 2) & 0x03FFFFFF), 0xD2800000, RET)
        t_box_j = caller(box_ro.replace("stack 16", "stack 0"), {"zero_count": get_first, "reset_count": box_j}, ro_null)
        self.assertIn("theorem jump2 ", t_box_j)
        self.assertIn("Now.jumpRows", t_box_j)
        self.assertIn("Hand.maybe", t_box_j)
        self.assertIn("c.call.d_none h0", t_box_j)
        # 3. Both or null, BL, writable rwArray (rwbox_bump_plus).
        box_rw = box + vec + "memory (b : rwStruct Box @ x0 or null) (v : rwStruct Row @ b.v or null) (d : rwArray U64 @ v.data length v.len) returns U64 @ x0\n  stack 16 calls zero_count"
        t_rw_bl = caller(box_rw, {"zero_count": bump_first, "reset_count": box_bl}, rw_null)
        self.assertIn("theorem call4 ", t_rw_bl)
        self.assertIn("written_rows c.call.d_given", t_rw_bl)
        self.assertIn("Hand.maybe", t_rw_bl)
        # 4. Caller or null, callee non-null (there_v): BL and tail jump.
        chk_bl = (0xB40000E0, 0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0x91000400, 0xA8C17BFD, RET, 0xD2800000, RET)
        t_chk_bl = caller(ro_null + "\n  stack 16 calls zero_count", {"zero_count": get_first_nn, "reset_count": chk_bl}, ro_nn)
        call_chk = " ".join(re.search(r"theorem call3 .*?:= by$", t_chk_bl, re.S | re.M)[0].split())
        self.assertIn("(there_v : m.v = some y_v)", call_chk)
        self.assertIn("(ptr_d : ∀ y0, m0.v = some y0 → y_v.data = y0.data := by simp_all)", call_chk)
        self.assertIn("(len_d : ∀ y0, m0.v = some y0 → y_v.len = y0.len := by simp_all)", call_chk)
        self.assertIn("Hand.block", t_chk_bl)
        chk_j = (0xB4000040, 0x14000000 | (-(len(get_first_nn) + 1) & 0x03FFFFFF), RET)
        t_chk_j = caller(ro_null + "\n  stack 0 calls zero_count", {"zero_count": get_first_nn, "reset_count": chk_j}, ro_nn)
        jump_chk = " ".join(re.search(r"theorem jump1 .*?:= by$", t_chk_j, re.S | re.M)[0].split())
        self.assertIn("(there_v : m.v = some y_v)", jump_chk)
        self.assertIn("Now.jumpRows", t_chk_j)
        self.assertIn("Hand.block", t_chk_j)
        # 5. Caller non-null, callee or null (Hand.some): tail jump and BL.
        nn_j = (0x14000000 | (-len(get_first) & 0x03FFFFFF),)
        t_nn_j = caller(ro_nn + "\n  stack 0 calls zero_count", {"zero_count": get_first, "reset_count": nn_j}, ro_null)
        self.assertIn("theorem jump0 ", t_nn_j)
        self.assertIn("Hand.some", t_nn_j)
        self.assertIn("Now.jumpRows", t_nn_j)
        nn_bl = (0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET)
        t_nn_bl = caller(ro_nn + "\n  stack 16 calls zero_count", {"zero_count": get_first, "reset_count": nn_bl}, ro_null)
        self.assertIn("theorem call2 ", t_nn_bl)
        self.assertIn("Hand.some", t_nn_bl)
        self.assertIn("Now.callRows", t_nn_bl)
        # 6. Caller or null unpacks v.data and v.len into registers for a callee taking a register array (cbz x0, +12; ldr x1, [x0, #8]; ldr x0, [x0]; b zero_count; ret).
        reg_callee = "memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
        reg_words = (0xB4000061, 0xF9400000, RET, 0xD2800000, RET)
        unpack_j = (0xB4000080, 0xF9400401, 0xF9400000, 0x14000000 | (-(len(reg_words) + 3) & 0x03FFFFFF), RET)
        t_reg = caller(ro_null + "\n  stack 0 calls zero_count", {"zero_count": reg_words, "reset_count": unpack_j}, reg_callee)
        self.assertIn("theorem jump3 ", t_reg)
        self.assertIn("(len_d : (x1).toNat = m.d.length)", t_reg)
        self.assertIn("From3 plan E s m0 r m (y_v.len)", t_reg)
        # Refusals:
        # a. Caller omits the array behind v.data.
        self.refused(vec + "memory (v : roStruct Row @ x0 or null) returns U64 @ x0\n  stack 0 calls zero_count",
                     "The memory line names no array behind v.data", words={"zero_count": get_first, "reset_count": nn_j}, callee=ro_null)
        # b. Callee writes rwArray behind or-null struct, caller only reads roArray.
        self.refused(ro_null + "\n  stack 0 calls zero_count",
                     "writes its d, which is d here. Then this function writes it, too: rwArray",
                     words={"zero_count": bump_first, "reset_count": (0x14000000 | (-len(bump_first) & 0x03FFFFFF),)},
                     callee=vec + "memory (v : roStruct Row @ x0 or null) (d : rwArray U64 @ v.data length v.len) returns U64 @ x0")
        # c. Callee writes rwStruct ... or null with an array, caller has non-null rwStruct.
        self.refused(vec + "memory (v : rwStruct Row @ x0) (d : rwArray U64 @ v.data length v.len) returns U64 @ x0\n  stack 0 calls zero_count",
                     "writes its v, which may be NULL, and v here may not",
                     words={"zero_count": bump_first, "reset_count": (0x14000000 | (-len(bump_first) & 0x03FFFFFF),)}, callee=rw_null)
        # d. Callee takes a length with factor > 1 behind an or-null struct: now supported via HandRows.whole_computed with explicit len_d.
        t_fac = caller(ro_null + "\n  stack 0 calls zero_count",
                       words={"zero_count": get_first, "reset_count": nn_j}, callee=ro_null.replace("length v.len", "length 2 * v.len"))
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", t_fac)
        self.assertIn("HandRows.whole_computed", t_fac)
        self.assertIn("amount_length g part", t_fac)
        self.assertIn("(len_d : ∀ y, m.v = some y → 2 * y.len.toNat = m.d.length)", t_fac)
        # e. Callee takes an array of different element size behind an or-null struct.
        self.refused(ro_null + "\n  stack 0 calls zero_count", "has elements of 8 here",
                     words={"zero_count": get_first, "reset_count": nn_j}, callee=ro_null.replace("roArray U64", "roArray U32"))

    def test_computed_lengths_handed_on_and_refusals(self):
        # 1. Callee takes register length (I32, U32, I64, and factor 2 * n): BL and tail jump.
        leaf = (0xD2800000, RET)
        bl_wrap = (0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, RET)
        jmp_wrap = (0x14000000 | (-len(leaf) & 0x03FFFFFF),)
        for ty, fac, lemma, conv, bits in (
            ("I32", 1, "count_computed_reg_signed", "toInt.toNat", 32),
            ("U32", 1, "count_computed_reg_unsigned", "toNat", 32),
            ("I64", 1, "count_computed_reg64_signed", "toInt.toNat", 64),
            ("I32", 2, "count_computed_reg_signed", "toInt.toNat", 32),
            ("U64", 2, "count_computed_reg64_unsigned", "toNat", 64),
        ):
            len_s = f"{fac} * n" if fac > 1 else "n"
            pref = f"{fac} * " if fac > 1 else ""
            cal = f"memory (d : roArray U64 @ x0 length {len_s}) (n : {ty} @ x1) returns U64 @ x0"
            for kind, stack, words, rule in (("bl", 16, bl_wrap, "Now.callRows"), ("jump", 0, jmp_wrap, "Now.jumpRows")):
                with self.subTest(reg=ty, fac=fac, kind=kind):
                    src = cal + f"\n  stack {stack} calls zero_count"
                    out = caller(src, {"zero_count": leaf, "reset_count": words}, cal)
                    self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", out)
                    self.assertIn(rule, out)
                    self.assertIn("HandRows.whole_computed", out)
                    self.assertIn(lemma, out)
                    expr = f"(x1).{conv}" if bits == 64 else f"(BitVec.setWidth {bits} x1).{conv}"
                    self.assertIn(f"(len_d : {pref}{expr} = m.d.length)", out)
                    memory.compared("reset_count", out)

        # 2. Length loaded from a signed struct field and passed to a callee taking I32 in x1 (tail jump).
        sl = "struct Slice size 16 align 8 [data : U64 @ 0, len : I32 @ 8]\n"
        sl_src = sl + "memory (sl : roStruct Slice @ x0) (d : roArray U64 @ sl.data length sl.len) returns U64 @ x0\n  stack 0 calls zero_count"
        i32_cal = "memory (d : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        # mov x1, x0; ldr x0, [x0]; ldr w1, [x1, #8]; b zero_count
        sl_jmp = (0xAA0003E1, 0xF9400000, 0xB9400821, 0x14000000 | (-(len(leaf) + 3) & 0x03FFFFFF))
        t_sl = caller(sl_src, {"zero_count": leaf, "reset_count": sl_jmp}, i32_cal)
        self.assertIn("Now.jumpRows", t_sl)
        self.assertIn("HandRows.whole_computed", t_sl)
        self.assertIn("count_computed_reg_signed", t_sl)
        self.assertIn("From3 plan E s m0 r m (BitVec.setWidth 64 m.sl.len)", t_sl)
        self.assertIn("(len_d : (BitVec.setWidth 32 x1).toInt.toNat = m.d.length)", t_sl)
        memory.compared("reset_count", t_sl)

        # 3. Signed struct field handed on: both or-null, caller or-null -> non-null, non-null -> or-null,
        #    matching factor 2, mismatched sign (U32 vs I32), and mismatched factor (1 vs 2).
        ivec = "struct Row size 16 align 8 [data : U64 @ 0, len : I32 @ 8]\n"
        uvec = "struct Row size 16 align 8 [data : U64 @ 0, len : U32 @ 8]\n"
        i_null = ivec + "memory (v : roStruct Row @ x0 or null) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        i_nn = ivec + "memory (v : roStruct Row @ x0) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        u_nn = uvec + "memory (v : roStruct Row @ x0) (d : roArray U64 @ v.data length v.len) returns U64 @ x0"
        # Both or null (BL and tail jump).
        for stack, words, rule in ((16, bl_wrap, "Now.callRows"), (0, jmp_wrap, "Now.jumpRows")):
            t_both = caller(i_null + f"\n  stack {stack} calls zero_count", {"zero_count": leaf, "reset_count": words}, i_null)
            self.assertIn(rule, t_both)
            self.assertIn("HandRows.whole_computed", t_both)
            self.assertIn("amount_stored_signed g part", t_both)
            self.assertIn("amount_stored_none zv", t_both)
            self.assertIn("y.len = y0.len := by first", t_both)
            memory.compared("reset_count", t_both)
        # Caller or null -> callee non-null (cbz x0, +8; b zero_count; ret).
        chk_j = (0xB4000040, 0x14000000 | (-(len(leaf) + 1) & 0x03FFFFFF), RET)
        t_cn = caller(i_null + "\n  stack 0 calls zero_count", {"zero_count": leaf, "reset_count": chk_j}, i_nn)
        self.assertIn("HandRows.whole_computed", t_cn)
        self.assertIn("amount_stored_signed to_v.given", t_cn)
        self.assertIn("y_v.len = y0.len := by simp_all", t_cn)
        # Caller non-null -> callee or null (Hand.some).
        t_nc = caller(i_nn + "\n  stack 0 calls zero_count", {"zero_count": leaf, "reset_count": jmp_wrap}, i_null)
        self.assertIn("HandRows.whole_computed", t_nc)
        self.assertIn("Hand.some", t_nc)
        self.assertIn("amount_stored_signed to_v.given", t_nc)
        self.assertIn("(len_d : m.v.len = m0.v.len := by rfl)", t_nc)
        # Matching factor 2 with signed field.
        i_nn2 = i_nn.replace("length v.len", "length 2 * v.len")
        t_f2 = caller(i_nn2 + "\n  stack 0 calls zero_count", {"zero_count": leaf, "reset_count": jmp_wrap}, i_nn2)
        self.assertIn("HandRows.whole_computed", t_f2)
        self.assertIn("(len_d : m.v.len = m0.v.len := by rfl)", t_f2)
        # Mismatched sign (caller U32 -> callee I32): author must prove len_d.
        t_sign = caller(u_nn + "\n  stack 0 calls zero_count", {"zero_count": leaf, "reset_count": jmp_wrap}, i_nn)
        self.assertIn("HandRows.whole_computed", t_sign)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", t_sign)
        self.assertIn("(len_d : m.v.len.toInt.toNat = m.d.length)", t_sign)
        memory.compared("reset_count", t_sign)
        # Mismatched factor (caller 1 * I32 -> callee 2 * I32): author must prove len_d.
        t_mf = caller(i_nn + "\n  stack 0 calls zero_count", {"zero_count": leaf, "reset_count": jmp_wrap}, i_nn2)
        self.assertIn("(len_d : 2 * m.v.len.toInt.toNat = m.d.length)", t_mf)

        # 4. Refusals for .computed hand-on.
        # Different field width in handed-on struct (I32 vs I64).
        ivec64 = "struct Row size 16 align 8 [data : U64 @ 0, len : I64 @ 8]\n"
        self.refused(i_nn + "\n  stack 0 calls zero_count", "Write the same struct line, with the same fields, in both descriptions",
                     words={"zero_count": leaf, "reset_count": jmp_wrap},
                     callee=ivec64 + "memory (v : roStruct Row @ x0) (d : roArray U64 @ v.data length v.len) returns U64 @ x0")
        # Callee writes rwArray with I32 length while caller only reads roArray.
        self.refused(i32_cal + "\n  stack 0 calls zero_count", "rwArray",
                     words={"zero_count": leaf, "reset_count": jmp_wrap},
                     callee=i32_cal.replace("roArray", "rwArray"))
        # Callee takes array of different element size with I32 length.
        self.refused(i32_cal + "\n  stack 0 calls zero_count", "has elements of 8 here",
                     words={"zero_count": leaf, "reset_count": jmp_wrap},
                     callee=i32_cal.replace("roArray U64", "roArray U32"))
        # Passing a non-zero offset (part of array) to a callee taking an I32-length array (add x0, x0, #8; b zero_count).
        part_j = (0x91002000, 0x14000000 | (-(len(leaf) + 1) & 0x03FFFFFF))
        self.refused(i32_cal + "\n  stack 0 calls zero_count", "not a part of one",
                     words={"zero_count": leaf, "reset_count": part_j}, callee=i32_cal)

class NamesOfTheLibrary(unittest.TestCase):
    """Lean refuses a file that imports two modules with the same full name. No build shows it as long as nobody imports both."""

    def names(self, path):
        spaces, found = [], set()
        for line in path.read_text(encoding="utf-8").splitlines():
            if m := re.match(r"(?:public |noncomputable |@\[expose\] )*(namespace|section)\b ?(\S*)", line):
                spaces.append(m[2] if m[1] == "namespace" else "")
            elif re.match(r"end\b", line) and spaces:
                spaces.pop()
            elif m := re.match(r"(?:@\[[^\]]*\] ?)*((?:public |protected |noncomputable |private )*)(?:def|theorem|abbrev|structure|inductive|class) (\S+)", line):
                if "private" not in m[1]:
                    found.add(".".join([s for s in spaces if s] + [m[2]]).removeprefix("_root_."))
        return found

    def test_the_modules_for_calls_share_no_full_name_with_another_one(self):
        folder = pathlib.Path(__file__).resolve().parents[2] / "CertiFFI/Card/Entry/CallSafety"
        ours = {"MemoryCall", "MemoryCallRows", "MemoryValues", "PlatformPages"}
        seen = {p.stem: self.names(p) for p in folder.glob("*.lean")}
        self.assertIn("CertiFFI.Card.Entry.CallSafety.Platform.Linked.Mapping.pagesOK", seen["PlatformStruct"])
        twice = [(a, b, n) for a in sorted(ours) for b in sorted(seen) if a != b for n in sorted(seen[a] & seen[b])]
        self.assertEqual(twice, [])
        self.assertIn("CertiFFI.Card.Entry.CallSafety.Platform.Linked.Mapping.outputPagesOK", seen["PlatformPages"])


class OwnValueTests(unittest.TestCase):
    """A function that keeps values of its own on its stack. The words are those of gcc -O2, but for `sub sp`, which stands as clang writes it."""
    RETURNS = COUNT.replace("void", "U64 @ x0") % ") (v : U64 @ x1" + "\n  stack %d calls zero_count"
    # stp x29, x30, [sp, #-32]!; mov x29, sp; stp x0, x1, [sp, #16]; bl zero_count; ldp x2, x1, [sp, #16]; ldr w0, [x2, #8];
    # ldp x29, x30, [sp], #32; add x0, x0, x1; ret
    ONE = [0xA9BE7BFD, 0x910003FD, 0xA90107E0, ("bl", "zero_count"), 0xA94107E2, 0xB9400840, 0xA8C27BFD, 0x8B010000, RET]
    # sub sp, sp, #32; stp x29, x30, [sp, #16]; add x29, sp, #16; str x1, [sp, #8]; bl zero_count; ldr x0, [sp, #8];
    # ldp x29, x30, [sp, #16]; add sp, sp, #32; ret
    SUB = [0xD10083FF, 0xA9017BFD, 0x910043FD, 0xF90007E1, ("bl", "zero_count"), 0xF94007E0, 0xA9417BFD, 0x910083FF, RET]

    def text(self, words, stack=32):
        return caller(self.RETURNS % stack, {"zero_count": CALL["zero_count"], "reset_count": tuple(words)})

    def refused(self, words, part, stack=32):
        with self.assertRaises((Exception, SystemExit)) as stop:
            self.text(words, stack)
        self.assertIn(part, str(stop.exception))

    def test_a_number_and_an_address_behind_the_call(self):
        text = self.text(self.ONE)
        way = heads(text)
        self.assertIn("(next : From3 plan E s m0 r m x1)", way["way0"])
        self.assertIn("(result : r = ((BitVec.setWidth 64 m.c.id) + own2, m))", way["way1"])
        self.assertIn("(16, (cBlock.base s)), (24, own2), ", text)
        for word in ("t.g", "below", "Block.base", "gpr"):
            self.assertNotIn(word, way["way0"] + way["way1"])

    def test_sub_sp(self):
        text = self.text(self.SUB)
        self.assertIn("(result : r = (own1, m))", heads(text)["way1"])
        self.assertIn("(FrameSlots.lower sp (by decide +kernel))", text)
        self.assertIn("(FrameSlots.move sp2 (by decide +kernel))", text)
        self.refused(self.SUB, "the function uses 32 bytes of its own stack here, and the description says stack 16", 16)

    def test_a_saved_register_with_a_new_value_goes_to_the_stack(self):
        # stp x29, x30, [sp, #-48]!; str x19, [sp, #16]; add x19, x1, #1; str x19, [sp, #24]; bl zero_count; ldr x8, [sp, #24]; add x0, x19, x8;
        # ldr x19, [sp, #16]; ldp x29, x30, [sp], #48; ret
        words = [0xA9BD7BFD, 0xF9000BF3, 0x91000433, 0xF9000FF3, ("bl", "zero_count"), 0xF9400FE8, 0x8B080260, 0xF9400BF3, 0xA8C37BFD, RET]
        self.assertIn("(24, own1), (16, s.regs.gpr[19])", self.text(words, 48))

    def test_an_address_inside_a_struct_is_named_as_such(self):
        # stp x29, x30, [sp, #-32]!; str x19, [sp, #16]; add x19, x0, #4; bl zero_count; ldr w0, [x19]; ldr x19, [sp, #16]; ldp x29, x30, [sp], #32; ret
        text = self.text([0xA9BE7BFD, 0xF9000BF3, 0x91001013, ("bl", "zero_count"), 0xB9400260, 0xF9400BF3, 0xA8C27BFD, RET])
        self.assertIn("x19 is the address of `c` plus 4 bytes", text)

    def test_the_last_store_counts(self):
        # str x1, [sp, #8]; str x0, [sp, #8], and behind the call ldr x0, [sp, #8]; ldr w0, [x0, #8]
        text = self.text([*self.SUB[:4], 0xF90007E0, *self.SUB[4:6], 0xB9400800, *self.SUB[6:]])
        self.assertIn("(result : r = ((BitVec.setWidth 64 m.c.id), m))", heads(text)["way1"])
        # str x1, [sp, #8]; str xzr, [sp, #8]
        text = self.text([*self.SUB[:4], 0xF90007FF, *self.SUB[4:]])
        self.assertIn("(next : From5 plan E s m0 r m (0#64))", heads(text)["way0"])
        self.assertIn(".pick [1, 2] rfl", text)

    def test_a_loop_with_a_call(self):
        """sum_ids of gcc: the sum and the counter are stored again in every round."""
        words = [0xA9BD7BFD, 0xD2800002, 0x910003FD, 0xF90017E1, 0xD2800001, 0xD503201F, 0xA90107E0, 0xF90013E2, ("bl", "zero_count"), 0xA94107E0,
                 0xF94013E2, 0xB9400803, 0x91000421, 0x8B030042, 0xF94017E3, 0xEB03003F, 0x54FFFEC1, 0xAA0203E0, 0xA8C37BFD, RET]
        text = caller(self.RETURNS % 48, {"zero_count": CALL["zero_count"], "reset_count": tuple(words)}, cuts=[6])
        self.assertIn("(next : From6 plan E s m0 r m (own2 + 1#64) (own3 + (BitVec.setWidth 64 m.c.id)) own4)", heads(text)["way2"])
        self.assertIn("(next : From6 plan E s m0 r m (0#64) (0#64) x1)", heads(text)["way0"])

    def test_refused(self):
        self.refused([*self.SUB[:3], 0xD503201F, *self.SUB[4:]], "a load from the own stack of something that the function did not save there")   # nop
        self.refused([*self.SUB[:5], 0xF94003E0, *self.SUB[6:]], "a load from the own stack of something that the function did not save there")   # ldr x0, [sp]
        self.refused([*self.SUB[:3], 0xB9000BE1, *self.SUB[4:]], "a 64-bit load on the own stack from a 32-bit place is not supported yet")       # str w1, [sp, #8]
        self.refused([*self.SUB[:7], 0x910043FF, RET], "at the return the stack pointer is not what it was at the call")                          # add sp, sp, #16
        # A value of its own in the place of x30: the return address is gone.
        self.refused([*self.SUB[:3], 0xF9000FE1, *self.SUB[4:5], 0xF9400FE0, *self.SUB[6:]], "at the return x30 is not what it was at the call")  # str x1, [sp, #24]

    def test_forms2_or_null_frame_slot_stp_and_callee_limits(self):
        # 03: store to rwStruct or null with stack frame uses there_<name> before self.cur updates
        src03 = "struct C size 4 align 4 [n : U32 @ 0]\nmemory (c : rwStruct C @ x0 or null) (v : U32 @ x1) returns void stack 16"
        # str x19, [sp, #-16]!; cbz x0, +8; str w1, [x0]; ldr x19, [sp], #16; ret
        t03 = ways(src03, [0xF81F0FF3, 0xB4000040, 0xB9000001, 0xF84107F3, RET])
        self.assertIn("(c_slot (m0 := m0) (s := s) there_c)", t03)
        self.assertNotIn("(c_slot rfl)", t03)
        # 11: stp uses storeData + half_x / half_w (not rd64G/rd32G + read_x/read_w)
        p64 = "struct P64 size 16 align 8 [a : U64 @ 0, b : U64 @ 8]\nmemory (st : rwStruct P64 @ x0) (a : U64 @ x1) (b : U64 @ x2) returns void"
        t64 = ways(p64, [0xA9000801, RET])  # stp x1, x2, [x0]; ret
        self.assertIn("WriteGen.half_x", t64)
        self.assertIn("LdstKit.storeData 64 1", t64)
        self.assertNotIn("rd64G", t64)
        p32 = "struct P32 size 8 align 4 [a : U32 @ 0, b : U32 @ 4]\nmemory (st : rwStruct P32 @ x0) (a : U32 @ x1) (b : U32 @ x2) returns void"
        t32 = ways(p32, [0x29000801, RET])  # stp w1, w2, [x0]; ret
        self.assertIn("WriteGen.half_w", t32)
        self.assertIn("LdstKit.storeData 32 1", t32)
        self.assertNotIn("rd32G", t32)
        # 10a: calling a callee that has assumes is refused cleanly before Writer.text(). One with constants is allowed: see ConstantCallTests.
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            elf = d / "f.elf"
            elf.write_bytes(laid({"g": (RET,), "f": (0xA9BF7BFD, ("bl", "g"), 0xA8C17BFD, RET)}))
            gdir = d / "OpenDoor" / "g"
            gdir.mkdir(parents=True)
            gsrc = "struct C size 4 align 4 [n : U32 @ 0]\nmemory (c : roStruct C @ x0) returns U32 @ x0 stack 16 assumes h"
            (gdir / "Memory.lean").write_text(memory.BEGIN + gsrc + memory.END, encoding="utf-8")
            with self.assertRaises(SystemExit) as stop:
                memory_ways.maker(elf, "f", [], d, ["g"], [])
            self.assertIn("calls g: it has `assumes`, which is not supported behind `calls` yet", str(stop.exception))

    def test_single_32bit_slot_at_multiple_of_4(self):
        # str w1, [sp, #12]; bl zero_count; ldr w0, [sp, #12]
        text = self.text([*self.SUB[:3], 0xB9000FE1, self.SUB[4], 0xB9400FE0, *self.SUB[6:]])
        way = heads(text)
        self.assertIn("(own1 : BitVec 32)", text)
        self.assertIn("(12, SlotVal.w own1)", text)
        self.assertIn("Now.pushW ", text)
        self.assertIn("Now.popW ", text)
        self.assertIn("Transfer.loadW _ (by decide)", text)
        self.assertIn("(next : From4 plan E s m0 r m (BitVec.setWidth 32 x1))", way["way0"])
        self.assertIn("(result : r = ((BitVec.setWidth 64 own1), m))", way["way1"])

    def test_pair_32bit_slots_at_multiple_of_4(self):
        # stp w1, w1, [sp, #4]; bl zero_count; ldp w0, w2, [sp, #4]; add x0, x0, x2
        text = self.text([*self.SUB[:3], 0x290087E1, self.SUB[4], 0x29408BE0, 0x8B020000, *self.SUB[6:]])
        way = heads(text)
        self.assertIn("(own1 : BitVec 32) (own2 : BitVec 32)", text)
        self.assertIn("(4, SlotVal.w own1), (8, SlotVal.w own2)", text)
        self.assertIn("Now.pushTwoW ", text)
        push = next(x for x in text.splitlines() if "Now.pushTwoW " in x)
        self.assertIn("stpLEW (IsaWitness.Forms.Impl.LdstKit.storeData 32 ", push)       # The words of Paths.lean: with `rd32G` Lean gives up.
        self.assertIn("WriteGen.half_w", push)
        self.assertNotIn("rd32G", push)
        self.assertIn("Now.popTwoW ", text)
        self.assertIn("(result : r = ((BitVec.setWidth 64 own1) + (BitVec.setWidth 64 own2), m))", way["way1"])

    def test_mixed_64_and_32bit_slots(self):
        # str x1, [sp, #8]; str w1, [sp, #4]; bl zero_count; ldr x0, [sp, #8]; ldr w2, [sp, #4]; add x0, x0, x2
        text = self.text([*self.SUB[:3], 0xF90007E1, 0xB90007E1, self.SUB[4], 0xF94007E0, 0xB94007E2, 0x8B020000, *self.SUB[6:]])
        way = heads(text)
        self.assertIn("(own1 : BitVec 32) (own2 : BitVec 64)", text)
        self.assertIn("(4, SlotVal.w own1), (8, own2)", text)
        self.assertIn("(result : r = (own2 + (BitVec.setWidth 64 own1), m))", way["way1"])
        # Reverse order: str w1, [sp, #4]; str x1, [sp, #8] — adjacent, neither dropped.
        text2 = self.text([*self.SUB[:3], 0xB90007E1, 0xF90007E1, self.SUB[4], 0xF94007E0, 0xB94007E2, 0x8B020000, *self.SUB[6:]])
        self.assertIn("(8, own2), (4, SlotVal.w own1)", text2)
        self.assertNotIn(".pick ", text2)

    def test_zero_register_32bit_stores(self):
        # str wzr, [sp, #12]; bl zero_count; ldr w0, [sp, #12]
        text = self.text([*self.SUB[:3], 0xB9000FFF, self.SUB[4], 0xB9400FE0, *self.SUB[6:]])
        self.assertIn("(next : From4 plan E s m0 r m (0#32))", heads(text)["way0"])
        self.assertIn("(Sail.BitVec.castWidth_eq _).trans rfl", text)
        # stp wzr, w1, [sp, #4]; bl zero_count; ldp w0, w2, [sp, #4]; add x0, x0, x2
        text2 = self.text([*self.SUB[:3], 0x290087FF, self.SUB[4], 0x29408BE0, 0x8B020000, *self.SUB[6:]])
        self.assertIn("(next : From4 plan E s m0 r m (0#32) (BitVec.setWidth 32 x1))", heads(text2)["way0"])
        self.assertIn("(WriteGen.two_w rfl ", text2)

    def test_32bit_store_of_a_fixed_number(self):
        # mov w1, #24; str w1, [sp, #4]; bl zero_count; ldr w0, [sp, #4]
        text = self.text([*self.SUB[:3], 0x52800301, 0xB90007E1, self.SUB[4], 0xB94007E0, *self.SUB[6:]])
        self.assertIn("(next : From5 plan E s m0 r m (24#32))", heads(text)["way0"])
        # Lean must see which numbers are compared: a bare `by decide` in this place left them open.
        self.assertIn(".trans (show BitVec.extractLsb' 0 32 24#64 = 24#32 by decide))", text)

    def test_registers_are_read_with_their_bound(self):
        # add x0, x0, x2 behind two loads: without the bound Lean looks for it again at each reading, which cost more than all the rest.
        text = self.text([*self.SUB[:3], 0xF90007E1, 0xB90007E1, self.SUB[4], 0xF94007E0, 0xB94007E2, 0x8B020000, *self.SUB[6:]])
        self.assertIn("baseRegs[0]'(by decide)", text)
        self.assertNotRegex(text, r"baseRegs\[\d+\](?!')")
        lookups = [line for line in text.splitlines() if re.match(r" *have arg\d+_\d+ :", line) and "write" in line]
        self.assertTrue(lookups)
        for line in lookups:
            self.assertIn("by simp only [write", line)
            self.assertIn("ne_eq, Nat.reduceEqDiff, not_false_eq_true", line)

    def test_32bit_store_of_callee_saved_is_always_own(self):
        # Clean x19 stored as w19 is kept as an own value, not a caller save.
        text = self.text([*self.SUB[:3], 0xB90007F3, self.SUB[4], 0xB94007E0, *self.SUB[6:]])
        self.assertIn("(4, SlotVal.w own1)", text)
        self.assertIn("kept 19 (by decide) (by decide) (by decide)", text)
        # Saving and loading w19 or w30 never restores x19 or x30.
        self.refused([*self.SUB[:3], 0xB90007F3, 0xAA0103F3, self.SUB[4], 0xB94007F3, *self.SUB[6:]],
                     "at the return x19 is not what it was at the call")
        self.refused([0xD10083FF, 0xB9000FFE, self.SUB[4], 0xB9400FFE, 0x910083FF, RET],
                     "at the return x30 is not what it was at the call")

    def test_partial_overlap_forgets_old_slot(self):
        # X at #8 then W at #12 forgets X at #8: loading X at #8 fails, loading W at #12 works.
        self.refused([*self.SUB[:3], 0xF90007E1, 0xB9000FE1, *self.SUB[4:]],
                     "a load from the own stack of something that the function did not save there")
        text = self.text([*self.SUB[:3], 0xF90007E1, 0xB9000FE1, self.SUB[4], 0xB9400FE0, *self.SUB[6:]])
        self.assertIn(".pick [1, 2] rfl", text)
        self.assertIn("(12, SlotVal.w own1)", text)
        # W at #12 then X at #8 forgets W at #12: loading X at #8 works, loading W at #12 is width mismatch.
        text2 = self.text([*self.SUB[:3], 0xB9000FE1, 0xF90007E1, *self.SUB[4:]])
        self.assertIn(".pick [1, 2] rfl", text2)
        self.assertIn("(8, own1)", text2)
        self.refused([*self.SUB[:3], 0xB9000FE1, 0xF90007E1, self.SUB[4], 0xB9400FE0, *self.SUB[6:]],
                     "a 32-bit load on the own stack from a 64-bit place is not supported yet")
        # X at #8 then pair W at #4 forgets X at #8.
        text3 = self.text([*self.SUB[:3], 0xF90007E1, 0x290087E1, self.SUB[4], 0x29408BE0, 0x8B020000, *self.SUB[6:]])
        self.assertIn(".pick [1, 2] rfl", text3)
        # W at #12 then pair W at #8 forgets old W at #12.
        text4 = self.text([*self.SUB[:3], 0xB9000FE1, 0x290107E1, self.SUB[4], 0x29410BE0, 0x8B020000, *self.SUB[6:]])
        self.assertIn(".pick [1, 2] rfl", text4)

    def test_different_widths_meeting_are_forgotten(self):
        # cbz x1 -> str w1, [sp, #8]; else str x1, [sp, #8]; join at bl zero_count.
        base = [0xD10083FF, 0xA9017BFD, 0xB90007E1, 0xB4000061, 0xF90007E1, 0x14000002, 0xB9000BE1, ("bl", "zero_count")]
        self.refused([*base, 0xF94007E0, 0xA9417BFD, 0x910083FF, RET],
                     "a load from the own stack of something that the function did not save there")
        self.refused([*base, 0xB9400BE0, 0xA9417BFD, 0x910083FF, RET],
                     "a load from the own stack of something that the function did not save there")
        # Slot #4 has the same width on both ways and stays; slot #8 is dropped.
        text = self.text([*base, 0xB94007E0, 0xA9417BFD, 0x910083FF, RET])
        self.assertIn("(4, SlotVal.w own1)", text)
        self.assertIn(".pick [1, 2, 3] rfl", text)
        # Branch (word 3 cbz) and jump (word 5 b) right behind stack stores use `by rw [pathK.afterW]` instead of `rfl` (avoids maxRecDepth).
        self.assertIn("have write3 : (path0.after3 img t).g = (path0.after2 img t).g := by rw [path0.after3]", text)
        self.assertIn("have write3 : (path1.after3 img t).g = (path1.after2 img t).g := by rw [path1.after3]", text)
        self.assertIn("have write5 : (path1.after5 img t).g = (path1.after4 img t).g := by rw [path1.after5]", text)

    def test_32bit_refusals(self):
        # 32-bit load from 64-bit place, low half (#8) and high half (#12), and pair hitting 64-bit place.
        self.refused([*self.SUB[:5], 0xB9400BE0, *self.SUB[6:]],
                     "a 32-bit load on the own stack from a 64-bit place is not supported yet")
        self.refused([*self.SUB[:5], 0xB9400FE0, *self.SUB[6:]],
                     "a 32-bit load on the own stack from a 64-bit place is not supported yet")
        self.refused([*self.SUB[:3], 0xB90007E1, 0xF90007E1, self.SUB[4], 0x29408BE0, *self.SUB[6:]],
                     "a 32-bit load on the own stack from a 64-bit place is not supported yet")
        # Misaligned 64-bit (#4) and 32-bit (#2).
        self.refused([*self.SUB[:3], 0xF80043E1, *self.SUB[4:]],
                     "stur of 8 bytes at sp + 4: this address is no multiple of 8")
        self.refused([*self.SUB[:3], 0xB80023E1, *self.SUB[4:]],
                     "stur of 4 bytes at sp + 2: this address is no multiple of 4")
        # Unscaled 8-bit/16-bit accesses (sturb/sturh/ldurb/ldurh), signed 8/16/32-bit loads, and index register on the own stack.
        self.refused([*self.SUB[:3], 0x380043E1, *self.SUB[4:]],
                     "an 8-bit sturb on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x780043E1, *self.SUB[4:]],
                     "a 16-bit sturh on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x390013E1, self.SUB[4], 0x384043E0, *self.SUB[6:]],
                     "an 8-bit ldurb on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x79000BE1, self.SUB[4], 0x784043E0, *self.SUB[6:]],
                     "a 16-bit ldurh on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0xB9000BE1, self.SUB[4], 0xB9800BE0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x390013E1, self.SUB[4], 0x39C013E0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x390013E1, self.SUB[4], 0x398013E0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x79000BE1, self.SUB[4], 0x79C00BE0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x79000BE1, self.SUB[4], 0x79800BE0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x390013E1, self.SUB[4], 0x38C043E0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        self.refused([*self.SUB[:3], 0x79000BE1, self.SUB[4], 0x78C043E0, *self.SUB[6:]],
                     "a load that keeps the sign on the own stack is not supported yet")
        # Width clashes involving 8-bit and 16-bit stack places.
        self.refused([*self.SUB[:3], 0x79000BE1, self.SUB[4], 0x394013E0, *self.SUB[6:]],
                     "a 8-bit load on the own stack from a 16-bit place is not supported yet")
        self.refused([*self.SUB[:3], 0x390013E1, self.SUB[4], 0x79400BE0, *self.SUB[6:]],
                     "a 16-bit load on the own stack from a 8-bit place is not supported yet")
        self.refused([*self.SUB[:5], 0x394023E0, *self.SUB[6:]],
                     "a 8-bit load on the own stack from a 64-bit place is not supported yet")
        self.refused([*self.SUB[:5], 0xF8616BE0, *self.SUB[6:]],
                     "an index register on the own stack is not supported yet")
        # Vector register on the own stack (str q0, [sp, #0]).
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "v.elf"
            elf.write_bytes(laid({"zero_count": CALL["zero_count"], "reset_count": (*self.SUB[:3], 0x3D8003E0, *self.SUB[4:])}))
            with self.assertRaises(SystemExit) as stop:
                memory.no_vectors(elf, ["reset_count"])
            self.assertIn("uses vector registers", str(stop.exception))



METER = "struct Meter size 16 align 8 [used : U64 @ 0, limit : U64 @ 8]\n"
RESTART = METER + "memory (c : rwStruct Meter @ x0) returns void"
RO_METER = METER + "memory (c : roStruct Meter @ x0) returns U64 @ x0"
RO_NULL_METER = METER + "memory (c : roStruct Meter @ x0 or null) returns U64 @ x0"
RW_NULL_METER = METER + "memory (c : rwStruct Meter @ x0 or null) returns void"
TWO_METERS = METER + "memory (a : rwStruct Meter @ x0) (b : rwStruct Meter @ x1) returns void"
CHARGE_METER = METER + "memory (c : rwStruct Meter @ x0) (n : U64 @ x1) returns U64 @ x0"
ARR_CALLEE = "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) returns void"
RO_ARR_CALLEE = "memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
STRUCT_AND_ARR = METER + "memory (c : rwStruct Meter @ x0) (d : rwArray U64 @ x1 length n) (n : U64 @ x2) returns void"


def multi_caller(source, words, callees, fn="caller", cuts=()):
    with tempfile.TemporaryDirectory() as d:
        elf, out = pathlib.Path(d) / "f.elf", pathlib.Path(d)
        elf.write_bytes(laid(words))
        for name, csrc in callees.items():
            place = out / "OpenDoor" / name
            place.mkdir(parents=True)
            (place / "Memory.lean").write_text(memory.Writer(name, memory.read(csrc), csrc, memory.RULES).text(), encoding="utf-8")
        m = memory.read(source)
        return memory.Writer(fn, m, source, memory.RULES).text(memory_ways.maker(elf, fn, list(cuts), out, m.calls))


class LocalStructTests(unittest.TestCase):
    # Reusable ARM64 instruction words:
    # stp x29,x30,[sp,#-32]! = 0xA9BE7BFD ; ldp x29,x30,[sp],#32 = 0xA8C27BFD
    # stp x29,x30,[sp,#-48]! = 0xA9BD7BFD ; ldp x29,x30,[sp],#48 = 0xA8C37BFD
    # stp x29,x30,[sp,#-64]! = 0xA9BC7BFD ; ldp x29,x30,[sp],#64 = 0xA8C47BFD
    # mov x29, sp = 0x910003FD ; str xzr,[x0] = 0xF900001F ; ldr x0,[x0] = 0xF9400000
    RESTART_W = (0xF900001F, RET)
    RO_W = (0xF9400000, RET)
    TWO_W = (0xF900001F, 0xF900003F, RET)

    def refused(self, source, words, callees, *parts, fn="caller"):
        with self.assertRaises((Exception, SystemExit)) as stop:
            multi_caller(source, words, callees, fn=fn)
        for part in parts:
            self.assertIn(part, str(stop.exception))

    def test_pointer_recognizes_stack_place(self):
        self.assertEqual(memory_ways.pointer("(below s 32 + BitVec.ofNat 64 16)"), ("stack", 16))
        self.assertEqual(memory_ways.pointer("(below s 48 + BitVec.ofNat 64 32)"), ("stack", 32))

    def test_local_64bit_struct_call(self):
        # stp x29,x30,[sp,#-32]!; mov x29,sp; ldr x2,[x0,#8]; str x1,[sp,#16]; str x2,[sp,#24];
        # add x0,sp,#16; bl restart; ldr x0,[sp,#16]; ldr x1,[sp,#24]; add x0,x0,x1; ldp x29,x30,[sp],#32; ret
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls restart"
        words = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0x910003FD, 0xF9400402, 0xF9000BE1, 0xF9000FE2,
                       0x910043E0, ("bl", "restart"), 0xF9400BE0, 0xF9400FE1, 0x8B010000, 0xA8C27BFD, RET),
        }
        text = multi_caller(src, words, {"restart": RESTART})
        self.assertIn("Now.callLocal", text)
        self.assertIn("[Owner.stack 16]", text)
        self.assertIn("Hand.onStack OpenDoor.restart.cBlock", text)
        self.assertIn("present_of_saves slots rfl", text)
        self.assertIn("written_local after.1", text)
        self.assertIn("rest.keepSlots", text)
        self.assertIn("slots1.addX", text)
        call = " ".join(re.search(r"theorem call6 .*?:= by$", text, re.S | re.M)[0].split())
        self.assertIn("(callee : OpenDoor.restart.Claim f)", call)
        for raw in ("t.g", "below", "Block.base"):
            self.assertNotIn(raw, call + heads(text)["way0"] + heads(text)["way1"])

    def test_local_32bit_struct_call(self):
        # Local Count (12 bytes: n@0, last@4, id@8) at sp+16.
        # stp x29,x30,[sp,#-32]!; str w1,[sp,#16]; str w1,[sp,#20]; str w1,[sp,#24];
        # add x0,sp,#16; bl zero_count; ldr w0,[sp,#16]; ldr w1,[sp,#24]; add w0,w0,w1; ldp x29,x30,[sp],#32; ret
        src = "struct Count size 12 align 4 [n : U32 @ 0, last : U32 @ 4, id : U32 @ 8]\nmemory (c : rwStruct Count @ x0) (v : U32 @ x1) returns U32 @ x0\n  stack 32 calls zero_count"
        words = {
            "zero_count": CALL["zero_count"],
            "caller": (0xA9BE7BFD, 0xB90013E1, 0xB90017E1, 0xB9001BE1,
                       0x910043E0, ("bl", "zero_count"), 0xB94013E0, 0xB9401BE1, 0x0B010000, 0xA8C27BFD, RET),
        }
        text = multi_caller(src, words, {"zero_count": COUNT % ""})
        self.assertIn("Now.callLocal", text)
        self.assertIn("[Owner.stack 16]", text)
        self.assertIn("slots.partW", text)
        self.assertIn("slots1.addW", text)
        self.assertIn("SlotVal.w", text)

    def test_local_ro_struct_and_nullable_ro_struct(self):
        # Callee only reads local Meter and returns U64; local's fields survive across call untouched.
        # stp x29,x30,[sp,#-32]!; str x1,[sp,#16]; str x2,[sp,#24]; add x0,sp,#16; bl peek;
        # ldr x1,[sp,#24]; add x0,x0,x1; ldp x29,x30,[sp],#32; ret
        src = METER + "memory (c : roStruct Meter @ x0) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 32 calls peek"
        words = {
            "peek": self.RO_W,
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0xF9000FE2, 0x910043E0, ("bl", "peek"),
                       0xF9400FE1, 0x8B010000, 0xA8C27BFD, RET),
        }
        text = multi_caller(src, words, {"peek": RO_METER})
        self.assertIn("Now.callLocal", text)
        self.assertIn("Hand.onStack OpenDoor.peek.cBlock", text)
        self.assertNotIn("written_local", text)
        self.assertIn("rest.keepSlots", text)
        # Nullable roStruct callee uses Hand.onStackSome and wraps input in some.
        text_null = multi_caller(src, words, {"peek": RO_NULL_METER})
        self.assertIn("Hand.onStackSome OpenDoor.peek.cBlock", text_null)
        self.assertIn("some (OpenDoor.peek.cCells", text_null)
        self.assertNotIn("written_local", text_null)

    def test_caller_and_local_in_same_call_and_two_locals_in_same_call(self):
        # 1) One caller struct (x0) and one local struct (x1 = sp+16) in the same call.
        # stp x29,x30,[sp,#-32]!; str x1,[sp,#16]; str x1,[sp,#24]; add x1,sp,#16; bl two;
        # ldr x0,[sp,#16]; ldp x29,x30,[sp],#32; ret
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls two"
        words = {
            "two": self.TWO_W,
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0xF9000FE1, 0x910043E1, ("bl", "two"),
                       0xF9400BE0, 0xA8C27BFD, RET),
        }
        text = multi_caller(src, words, {"two": TWO_METERS})
        self.assertIn("Now.callLocal", text)
        self.assertIn("[Owner.obj 0, Owner.stack 16]", text)
        self.assertIn("Hand.block", text)
        self.assertIn("Hand.onStack OpenDoor.two.bBlock", text)
        self.assertIn("written_local after.2.1", text)
        # 2) Two distinct local structs at sp+16 and sp+32 in the same call (via copy & offset).
        # stp x29,x30,[sp,#-64]!; str x19,[sp,#48]; str x1,[sp,#16]; str x1,[sp,#24];
        # str x1,[sp,#32]; str x1,[sp,#40]; add x19,sp,#16; mov x0,x19; add x1,x19,#16;
        # bl two; ldr x0,[sp,#16]; ldr x1,[sp,#32]; add x0,x0,x1; ldr x19,[sp,#48]; ldp x29,x30,[sp],#64; ret
        src2 = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 64 calls two"
        words2 = {
            "two": self.TWO_W,
            "caller": (0xA9BC7BFD, 0xF9001BF3, 0xF9000BE1, 0xF9000FE1,
                       0xF90013E1, 0xF90017E1, 0x910043F3, 0xAA1303E0, 0x91004261,
                       ("bl", "two"), 0xF9400BE0, 0xF94013E1, 0x8B010000, 0xF9401BF3, 0xA8C47BFD, RET),
        }
        text2 = multi_caller(src2, words2, {"two": TWO_METERS})
        self.assertIn("[Owner.stack 16, Owner.stack 32]", text2)
        self.assertIn("written_local after.1", text2)
        self.assertIn("written_local after.2.1", text2)
        self.assertIn("FrameSlots.move rfl (by decide +kernel)", text2)
        # 3) Subtracting an offset from a stack address (add x19, sp, #32; sub x0, x19, #16).
        src3 = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 64 calls restart"
        words3 = {
            "restart": self.RESTART_W,
            "caller": (0xA9BC7BFD, 0xF9001BF3, 0xF9000BE1, 0xF9000FE1,
                       0x910083F3, 0xD1004260, ("bl", "restart"),
                       0xF9400BE0, 0xF9401BF3, 0xA8C47BFD, RET),
        }
        text3 = multi_caller(src3, words3, {"restart": RESTART})
        self.assertIn("[Owner.stack 16]", text3)
        self.assertIn("FrameSlots.lower rfl (by decide +kernel)", text3)

    def test_refuse_unwritten_and_partial_local(self):
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls restart"
        # Completely unwritten local (like fresh).
        words_unwritten = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "restart"), 0xF9400BE0, 0xA8C27BFD, RET),
        }
        self.refused(src, words_unwritten, {"restart": RESTART}, "is not written before the call", "readable on entry")
        # Partially written local (used written, limit unwritten) for rwStruct.
        words_partial = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E0, ("bl", "restart"), 0xF9400BE0, 0xA8C27BFD, RET),
        }
        self.refused(src, words_partial, {"restart": RESTART}, "limit", "is not written before the call")
        # Partially written local for roStruct.
        src_ro = METER + "memory (c : roStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls peek"
        words_partial_ro = {
            "peek": self.RO_W,
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E0, ("bl", "peek"), 0xA8C27BFD, RET),
        }
        self.refused(src_ro, words_partial_ro, {"peek": RO_METER}, "limit", "is not written before the call")
        # Padded struct with unwritten padding bytes (size 16, only field used @ 0).
        padded = "struct Pad size 16 align 8 [used : U64 @ 0]\nmemory (c : rwStruct Pad @ x0) returns void"
        self.refused(src, words_partial, {"restart": padded}, "unwritten bytes", "readable on entry")
        # Width mismatch: 32-bit store covering an 8-byte field.
        words_width = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0xB90013E1, 0xF9000FE1, 0x910043E0, ("bl", "restart"), 0xF9400BE0, 0xA8C27BFD, RET),
        }
        self.refused(src, words_width, {"restart": RESTART}, "64-bit field used", "32-bit stack slot")
        # Local overlapping saved callee-saved register x29/x30 (sub sp,sp,#32; stp x29,x30,[sp,#16]; add x0,sp,#16; bl restart).
        # sub sp,sp,#32 = 0xD10083FF ; stp x29,x30,[sp,#16] = 0xA9017BFD ; ldp x29,x30,[sp,#16] = 0xA9417BFD ; add sp,sp,#32 = 0x910083FF
        words_saved = {
            "restart": self.RESTART_W,
            "caller": (0xD10083FF, 0xA9017BFD, 0x910043E0, ("bl", "restart"), 0xAA1F03E0, 0xA9417BFD, 0x910083FF, RET),
        }
        self.refused(src, words_saved, {"restart": RESTART}, "overlaps saved register")

    def test_refuse_same_local_twice_and_overlapping_locals(self):
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls two"
        # Same local handed twice via two add x?, sp, #16.
        words_dup = {
            "two": self.TWO_W,
            "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE1, 0x910043E0, 0x910043E1, ("bl", "two"), 0xF9400BE0, 0xA8C37BFD, RET),
        }
        self.refused(src, words_dup, {"two": TWO_METERS}, "same local struct", "twice")
        # Same local handed twice via mov x1, x0.
        words_dup_mov = {
            "two": self.TWO_W,
            "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE1, 0x910043E0, 0xAA0003E1, ("bl", "two"), 0xF9400BE0, 0xA8C37BFD, RET),
        }
        self.refused(src, words_dup_mov, {"two": TWO_METERS}, "same local struct", "twice")
        # Overlapping locals at sp+16 (bytes 16..32) and sp+24 (bytes 24..40).
        words_ov = {
            "two": self.TWO_W,
            "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE1, 0xF90013E1, 0x910043E0, 0x910063E1, ("bl", "two"), 0xF9400BE0, 0xA8C37BFD, RET),
        }
        self.refused(src, words_ov, {"two": TWO_METERS}, "overlapping local structs")

    def test_refuse_local_below_sp_or_beyond_stack(self):
        src32 = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls restart"
        # Below sp: sub x0, sp, #16 (0xD10043E0) with sp=0 -> k = -16 < 0.
        words_below = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0xD10043E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C27BFD, RET),
        }
        self.refused(src32, words_below, {"restart": RESTART}, "reaches below sp")
        # Below sp with positive k: stack 48, stp x29,x30,[sp,#-32]! (sp=16), sub x0,sp,#8 (k=8 < 16).
        # sub x0, sp, #8 = 0xD10023E0
        src48 = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls restart"
        words_below2 = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0xD10023E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C27BFD, RET),
        }
        self.refused(src48, words_below2, {"restart": RESTART}, "reaches below sp")
        # Offset 0 of declared stack (could be NULL): stack 32, stp x29,x30,[sp,#-32]!, add x0,sp,#0 (0x910003E0).
        words_zero = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0x910003E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C27BFD, RET),
        }
        self.refused(src32, words_zero, {"restart": RESTART}, "offset 0 of the declared stack")
        # Beyond declared stack: stack 32, sp=0, add x0, sp, #24 (bytes 24..40 > 32).
        words_beyond = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0x910063E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C27BFD, RET),
        }
        self.refused(src32, words_beyond, {"restart": RESTART}, "reaches beyond the declared stack")

    def test_refuse_wrong_alignment(self):
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls restart"
        # align 8 at sp+20 (add x0, sp, #20 = 0x910053E0).
        words_al8 = {
            "restart": self.RESTART_W,
            "caller": (0xA9BD7BFD, 0x910053E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C37BFD, RET),
        }
        self.refused(src, words_al8, {"restart": RESTART}, "wrong alignment for align 8")
        # align 4 at sp+18 (add x0, sp, #18 = 0x91004BE0).
        words_al4 = {
            "zero_count": CALL["zero_count"],
            "caller": (0xA9BD7BFD, 0x91004BE0, ("bl", "zero_count"), 0xAA1F03E0, 0xA8C37BFD, RET),
        }
        self.refused(src.replace("calls restart", "calls zero_count"), words_al4, {"zero_count": COUNT % ""}, "wrong alignment for align 4")
        # align 16 at sp+24 (add x0, sp, #24 = 0x910063E0).
        big16 = "struct Big size 16 align 16 [used : U64 @ 0, limit : U64 @ 8]\nmemory (c : rwStruct Big @ x0) returns void"
        words_al16 = {
            "restart": self.RESTART_W,
            "caller": (0xA9BD7BFD, 0x910063E0, ("bl", "restart"), 0xAA1F03E0, 0xA8C37BFD, RET),
        }
        self.refused(src, words_al16, {"restart": big16}, "wrong alignment for align 16")

    def test_refuse_local_address_stored_returned_or_as_number(self):
        # 1) Stored into a caller struct field (64-bit str x2, [x0]).
        src_store = METER + "memory (c : rwStruct Meter @ x0) returns void\n  stack 32"
        # stp x29,x30,[sp,#-32]!; add x2,sp,#16 (0x910043E2); str x2,[x0] (0xF9000002); ldp x29,x30,[sp],#32; ret
        self.refused(src_store, {"caller": (0xA9BE7BFD, 0x910043E2, 0xF9000002, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        # 2) Stored into a caller 32-bit struct field (str w2, [x0] = 0xB9000002).
        src_store32 = COUNT % "" + "\n  stack 32"
        self.refused(src_store32, {"caller": (0xA9BE7BFD, 0x910043E2, 0xB9000002, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        # 3) Stored onto own stack (str x2, [sp, #16] = 0xF9000BE2, then read back so live).
        src_own = METER + "memory (c : roStruct Meter @ x0) returns U64 @ x0\n  stack 32"
        self.refused(src_own, {"caller": (0xA9BE7BFD, 0x910043E2, 0xF9000BE2, 0xF9400BE0, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        # 4) Returned directly (U64 and U32).
        src_ret = METER + "memory (c : roStruct Meter @ x0) returns U64 @ x0\n  stack 32"
        self.refused(src_ret, {"caller": (0xA9BE7BFD, 0x910043E0, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        src_ret32 = METER + "memory (c : roStruct Meter @ x0) returns U32 @ x0\n  stack 32"
        self.refused(src_ret32, {"caller": (0xA9BE7BFD, 0x910043E0, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        # 5) Returned or stored after arithmetic (add x2, sp, #16; add x2, x2, x1; ...).
        src_ret_add = METER + "memory (c : roStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32"
        self.refused(src_ret_add, {"caller": (0xA9BE7BFD, 0x910043E0, 0x8B010000, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        src_store_add = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 32"
        self.refused(src_store_add, {"caller": (0xA9BE7BFD, 0x910043E2, 0x8B010042, 0xF9000002, 0xA8C27BFD, RET)},
                     {}, "cannot be stored in memory or returned")
        # 6) Handed to a callee's number argument (charge(m, (uint64_t)&l)).
        src_num = METER + "memory (c : rwStruct Meter @ x0) returns U64 @ x0\n  stack 32 calls charge"
        words_num = {
            "charge": (0xAA0103E0, RET),
            "caller": (0xA9BE7BFD, 0x910043E1, ("bl", "charge"), 0xA8C27BFD, RET),
        }
        self.refused(src_num, words_num, {"charge": CHARGE_METER}, "gets a number (n) in x1", "not the address of a local")
        # 7) Load through a copy of sp (add x2, sp, #16; ldr x0, [x2]).
        self.refused(src_own, {"caller": (0xA9BE7BFD, 0xF9000BFF, 0x910043E2, 0xF9400040, 0xA8C27BFD, RET)},
                     {}, "through a copy of the stack pointer")

    def test_refuse_local_array_and_other_unsupported_local_forms(self):
        # 1) Local array with length in register passed to rwArray callee -> refused.
        src_arr = METER + "memory (c : rwStruct Meter @ x0) (n : U64 @ x1) returns void\n  stack 32 calls clear"
        words_arr = {
            "clear": (RET,),
            "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "clear"), 0xA8C27BFD, RET),
        }
        self.refused(src_arr, words_arr, {"clear": ARR_CALLEE}, "whose length is in a register", "Only a local array of fixed length is supported yet")
        # 2) Local array with length in register passed to roArray callee -> refused.
        src_ro_arr = METER + "memory (c : roStruct Meter @ x0) (n : U64 @ x1) returns U64 @ x0\n  stack 32 calls first"
        words_ro_arr = {
            "first": (0xAA1F03E0, RET),
            "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "first"), 0xA8C27BFD, RET),
        }
        self.refused(src_ro_arr, words_ro_arr, {"first": RO_ARR_CALLEE}, "whose length is in a register", "Only a local array of fixed length is supported yet")
        # 3) Local struct combined with a caller array in the same call -> now supported via Now.callLocalRows!
        src_mix = "memory (d : rwArray U64 @ x1 length n) (n : U64 @ x2) (v : U64 @ x3) returns void\n  stack 32 calls mix"
        words_mix = {
            "mix": (RET,),
            "caller": (0xA9BE7BFD, 0xF9000BE3, 0xF9000FE3, 0x910043E0, ("bl", "mix"), 0xA8C27BFD, RET),
        }
        out_mix = multi_caller(src_mix, words_mix, {"mix": STRUCT_AND_ARR})
        self.assertIn("Now.callLocalRows", out_mix)
        self.assertIn("Owner.stack 16", out_mix)
        self.assertIn("Owner.obj 0", out_mix)
        # 4) Written local struct passed to a nullable rwStruct callee -> still refused.
        src_rw_null = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls restart"
        words_rw_null = {
            "restart": self.RESTART_W,
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0xF9000FE1, 0x910043E0, ("bl", "restart"), 0xF9400BE0, 0xA8C27BFD, RET),
        }
        self.refused(src_rw_null, words_rw_null, {"restart": RW_NULL_METER}, "may be NULL, and a local struct on the stack cannot be NULL")


OUT_METER = METER + "memory (c : outStruct Meter @ x0) (limit : U64 @ x1) returns void"
READING = "struct Reading size 8 align 4 [value : U32 @ 0, unit : U16 @ 4, valid : U8 @ 6, channel : U8 @ 7]\n"
OUT_READING = READING + "memory (r : outStruct Reading @ x0) (v : U32 @ x1) (u : U32 @ x2) (ok : U32 @ x3) returns void"
RO_READING = READING + "memory (r : roStruct Reading @ x0) returns U64 @ x0"
PADDED = "struct Padded size 16 align 8 [a : U32 @ 0, b : U64 @ 8]\n"
OUT_PADDED = PADDED + "memory (q : outStruct Padded @ x0) (v : U64 @ x1) returns void"
RW_PADDED = PADDED + "memory (q : rwStruct Padded @ x0) returns void"
FILL_ARR = METER + "memory (c : outStruct Meter @ x0) (d : rwArray U64 @ x1 length n) (n : U64 @ x2) returns void"


class OutStructAndNarrowStackTests(unittest.TestCase):
    START_W = (0xF900001F, 0xF9000401, RET)      # str xzr, [x0, #0]; str x1, [x0, #8]; ret
    ADD_W = (0xF9400002, 0x8B010042, 0xF9000002, RET)  # ldr x2, [x0]; add x2, x2, x1; str x2, [x0]; ret
    SAMPLE_W = (0xB9000001, 0x79000802, 0x39001803, 0x39001C1F, RET)  # str w1,[x0]; strh w2,[x0,#4]; strb w3,[x0,#6]; strb wzr,[x0,#7]; ret

    def refused_leaf(self, source, words, *parts, cuts=()):
        with self.assertRaises(memory_ways.Gap) as stop:
            ways(source, words, cuts=cuts)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def refused_call(self, source, words, callees, *parts, cuts=()):
        with self.assertRaises(memory_ways.Gap) as stop:
            multi_caller(source, words, callees, cuts=cuts)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def test_leaf_out_struct_stp_overwrite_and_branch_order(self):
        # Single stores.
        out = ways(OUT_METER, self.START_W)
        self.assertIn("finish_fill", out)
        self.assertIn("store_c_used", out)
        self.assertIn("store_c_limit", out)
        self.assertNotIn("load_c_", out)
        # Overwrite a written field and use stp on outStruct.
        out_stp = ways(OUT_METER, (0xF9000001, 0xA900041F, RET))
        self.assertIn("pickFill", out_stp)
        self.assertIn("store_c_used_limit", out_stp)
        self.assertIn("finish_fill", out_stp)
        # Two branches write fields in opposite orders and meet at a cut.
        out_br = ways(OUT_METER, (0xB4000081, 0xF900001F, 0xF9000401, 0x14000003, 0xF9000401, 0xF900001F, RET), cuts=(6,))
        self.assertIn("pick_f_c", out_br)
        self.assertIn("finish_fill", out_br)

    def test_leaf_out_struct_refusals(self):
        # Missing field on single path.
        self.refused_leaf(OUT_METER, (0xF900001F, RET), "field `limit` of outStruct `c` has not been written on this path")
        # Field written on one branch, missing on the other branch (cbz x1, +2; str x1, [x0, #8]; ret).
        self.refused_leaf(OUT_METER, (0xF900001F, 0xB4000041, 0xF9000401, RET),
                          "field `limit` of outStruct `c` has not been written on this path")
        # Load from outStruct before writing.
        self.refused_leaf(OUT_METER, (0xF9400002, 0xF900001F, 0xF9000401, RET),
                          "cannot load c.used: c is an outStruct (write-only, no read permission)")
        # Load from outStruct AFTER writing that very field now succeeds (and loads only the written field).
        out_read = ways(OUT_METER, (0xF900001F, 0xF9400002, 0xF9000401, RET))
        self.assertIn("load_c_used", out_read)
        self.assertNotIn("load_c_limit", out_read)

    def test_caller_local_to_out_struct_and_partial_overwrite(self):
        # Unwritten local passed to outStruct callee (like opened).
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls start"
        words = {
            "start": self.START_W,
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "start"), 0xF9400BE0, 0xF9400FE2, 0x8B020000, 0xA8C37BFD, RET),
        }
        out = multi_caller(src, words, {"start": OUT_METER})
        self.assertIn("Hand.onStack OpenDoor.start.cBlock", out)
        self.assertIn("rcases h with h | h <;> cases h", out)
        self.assertIn("0#64", out)
        self.assertIn("written_local", out)
        self.assertIn("slots1.addX", out)
        # Partially written local (64-bit at +16 and 32-bit at +24) passed to outStruct callee: old slots forgotten.
        words_part = {
            "start": self.START_W,
            "caller": (0xA9BD7BFD, 0xF9000BE1, 0xB9001BE1, 0x910043E0, ("bl", "start"),
                       0xF9400BE0, 0xF9400FE2, 0x8B020000, 0xA8C37BFD, RET),
        }
        out_part = multi_caller(src, words_part, {"start": OUT_METER})
        self.assertIn("Hand.onStack OpenDoor.start.cBlock", out_part)
        self.assertIn("written_local", out_part)
        # Unwritten local filled by outStruct callee, then passed to rwStruct callee (like twostep).
        src2 = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls start, add"
        words2 = {
            "start": self.START_W,
            "add": self.ADD_W,
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "start"), 0x910043E0, 0xD28000A1, ("bl", "add"),
                       0xF9400BE0, 0xA8C37BFD, RET),
        }
        out2 = multi_caller(src2, words2, {"start": OUT_METER, "add": CHARGE_METER.replace("returns U64 @ x0", "returns void")})
        self.assertIn("call2", out2)
        self.assertIn("call5", out2)
        # Padded local filled by outStruct callee: reading fields ok; passing to rwStruct refused (unwritten padding).
        src_pad = PADDED + "memory (q : rwStruct Padded @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 48 calls fill_p"
        words_pad = {
            "fill_p": (0xB9000001, 0xF9000401, RET),
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "fill_p"), 0xF9400FE0, 0xA8C37BFD, RET),
        }
        self.assertIn("written_local", multi_caller(src_pad, words_pad, {"fill_p": OUT_PADDED}))
        src_pad_bad = PADDED + "memory (q : rwStruct Padded @ x0) (v : U64 @ x1) returns void\n  stack 48 calls fill_p, touch_p"
        words_pad_bad = {
            "fill_p": (0xB9000001, 0xF9000401, RET),
            "touch_p": (RET,),
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "fill_p"), 0x910043E0, ("bl", "touch_p"), 0xA8C37BFD, RET),
        }
        self.refused_call(src_pad_bad, words_pad_bad, {"fill_p": OUT_PADDED, "touch_p": RW_PADDED},
                          "with unwritten bytes", "requires all 16 bytes to be readable on entry")
        # Unwritten local to rwStruct or roStruct callee is still refused (as local/fresh).
        src_rw = METER + "memory (c : rwStruct Meter @ x0) returns void\n  stack 48 calls restart"
        self.refused_call(src_rw, {"restart": (0xF900001F, 0xF900041F, RET), "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "restart"), 0xA8C37BFD, RET)},
                          {"restart": RESTART}, "not written before the call", "rwStruct")
        src_ro = METER + "memory (c : roStruct Meter @ x0) returns U64 @ x0\n  stack 48 calls readm"
        self.refused_call(src_ro, {"readm": (0xF9400000, RET), "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "readm"), 0xA8C37BFD, RET)},
                          {"readm": RO_METER}, "not written before the call", "roStruct")

    def test_caller_struct_to_callee_out_struct_and_refusals(self):
        # Caller rwStruct -> callee outStruct.
        src_rw = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 16 calls start"
        words = {"start": self.START_W, "caller": (0xA9BF7BFD, ("bl", "start"), 0xA8C17BFD, RET)}
        out_rw = multi_caller(src_rw, words, {"start": OUT_METER})
        self.assertIn("Hand.block", out_rw)
        self.assertIn("written_block", out_rw)
        # Caller outStruct -> callee outStruct (both plain and with array / Now.callRows).
        src_out = METER + "memory (c : outStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 16 calls start"
        out_out = multi_caller(src_out, words, {"start": OUT_METER})
        self.assertIn("Hand.fill", out_out)
        self.assertIn("written_fill", out_out)
        self.assertIn("finish_fill", out_out)
        src_arr = FILL_ARR + "\n  stack 16 calls fill_arr"
        words_arr = {"fill_arr": (0xF900001F, 0xF9000402, RET), "caller": (0xA9BF7BFD, ("bl", "fill_arr"), 0xA8C17BFD, RET)}
        out_arr = multi_caller(src_arr, words_arr, {"fill_arr": FILL_ARR})
        self.assertIn("Now.callRows", out_arr)
        self.assertIn("Hand.fill (fs := [OpenDoor.fill_arr.code])", out_arr)
        # Caller outStruct -> callee rwStruct or roStruct refused (even after an outStruct callee filled it).
        self.refused_call(METER + "memory (c : outStruct Meter @ x0) returns void\n  stack 16 calls restart",
                          {"restart": (0xF900001F, 0xF900041F, RET), "caller": (0xA9BF7BFD, ("bl", "restart"), 0xA8C17BFD, RET)},
                          {"restart": RESTART}, "An outStruct has no read permission")
        self.refused_call(METER + "memory (c : outStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 32 calls start, add",
                          {"start": self.START_W, "add": self.ADD_W,
                           "caller": (0xA9BE7BFD, 0xF9000BF3, 0xAA0003F3, ("bl", "start"), 0xAA1303E0, 0xD28000A1, ("bl", "add"), 0xF9400BF3, 0xA8C27BFD, RET)},
                          {"start": OUT_METER, "add": CHARGE_METER.replace("returns U64 @ x0", "returns void")},
                          "An outStruct has no read permission")
        self.refused_call(METER + "memory (c : outStruct Meter @ x0) returns U64 @ x0\n  stack 16 calls readm",
                          {"readm": (0xF9400000, RET), "caller": (0xA9BF7BFD, ("bl", "readm"), 0xA8C17BFD, RET)},
                          {"readm": RO_METER}, "An outStruct has no read permission")

    def test_narrow_16_and_8bit_stack_slots(self):
        # Direct strhU/strbU (including wzr) and ldrhU/ldrbU on own stack with zero-extension.
        src = METER + "memory (c : roStruct Meter @ x0) (v : U32 @ x1) (u : U32 @ x2) returns U64 @ x0\n  stack 32"
        words = (0xA9BE7BFD, 0x790023E1, 0x39004BE2, 0x79002BFF, 0x39005BFF,
                 0x794023E0, 0x39404BE3, 0x79402BE4, 0x39405BE5,
                 0x0B030000, 0x0B040000, 0x0B050000, 0xA8C27BFD, RET)
        out = ways(src, words)
        for token in ("Now.pushH", "Now.pushB", "Now.popH", "Now.popB", "SlotVal.h", "SlotVal.b"):
            self.assertIn(token, out)
        # Callee fills Reading local with 16-bit and 8-bit fields, caller reads them (like probe).
        src_p = METER + "memory (c : rwStruct Meter @ x0) (v : U32 @ x1) (u : U32 @ x2) (ok : U32 @ x3) returns U64 @ x0\n  stack 48 calls sample"
        words_p = {
            "sample": self.SAMPLE_W,
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "sample"), 0x79402BE0, 0x39405BE2, 0x0B020000, 0xA8C37BFD, RET),
        }
        out_p = multi_caller(src_p, words_p, {"sample": OUT_READING})
        for token in ("slots1.addH", "slots1.addB", "Now.popH", "Now.popB"):
            self.assertIn(token, out_p)
        # Caller writes Reading local with strU/strhU/strbU and passes it to roStruct callee (Saves.partH/partB).
        src_r = METER + "memory (c : roStruct Meter @ x0) (v : U32 @ x1) (u : U32 @ x2) (ok : U32 @ x3) returns U64 @ x0\n  stack 48 calls read_r"
        words_r = {
            "read_r": (0xB9400004, 0x79400801, 0x39401802, 0x39401C03, 0x0B010080, 0x0B020000, 0x0B030000, RET),
            "caller": (0xA9BD7BFD, 0xB90013E1, 0x79002BE2, 0x39005BE3, 0x39005FFF, 0x910043E0, ("bl", "read_r"), 0xA8C37BFD, RET),
        }
        out_r = multi_caller(src_r, words_r, {"read_r": RO_READING})
        for token in ("slots.partW", "slots.partH", "slots.partB"):
            self.assertIn(token, out_r)


class LocalStructWithArraysAndLocalArrayTests(unittest.TestCase):
    """Tests for Goal A (local struct + caller arrays) and Goal B (fixed-length local arrays, overlapping ro locals)."""
    # Reusable ARM64 instructions:
    # stp x29,x30,[sp,#-32]! = 0xA9BE7BFD ; ldp x29,x30,[sp],#32 = 0xA8C27BFD
    # stp x29,x30,[sp,#-48]! = 0xA9BD7BFD ; ldp x29,x30,[sp],#48 = 0xA8C37BFD
    # stp x29,x30,[sp,#-64]! = 0xA9BC7BFD ; ldp x29,x30,[sp],#64 = 0xA8C47BFD
    # stp x1,x2,[sp,#16] = 0xA9010BE1 ; stp x1,x2,[sp,#32] = 0xA9020BE1
    # add x0,sp,#16 = 0x910043E0 ; add x0,sp,#32 = 0x910083E0 ; add x1,sp,#16 = 0x910043E1 ; add x1,sp,#32 = 0x910083E1
    # add x2,sp,#32 = 0x910083E2 ; add x1,sp,#24 = 0x910063E1 ; add x0,sp,#20 = 0x910053E0 ; add x0,sp,#24 = 0x910063E0
    # sub x0,sp,#8 = 0xD10023E0 ; str x1,[sp,#16] = 0xF9000BE1 ; str x2,[sp,#24] = 0xF9000FE2
    # ldr x0,[sp,#16] = 0xF9400BE0 ; ldr x0,[sp,#24] = 0xF9400FE0 ; ldr x0,[sp,#32] = 0xF94013E0 ; ldr x0,[sp,#40] = 0xF94017E0
    LONGS = "struct Longs size 16 align 8 [data : U64 @ 0, len : U64 @ 8]\n"
    PAIR_SUM = "memory (d : roArray U64 @ x0 length 2) returns U64 @ x0"
    FOLD = "memory (a : rwArray U64 @ x0 length 2) returns void"
    FOLD32 = "memory (a : rwArray U32 @ x0 length 2) returns void"
    FOLD16 = "memory (a : rwArray U16 @ x0 length 2) returns void"
    FOLD8 = "memory (a : rwArray U8 @ x0 length 2) returns void"
    TWO_RO_METERS = METER + "memory (a : roStruct Meter @ x0) (b : roStruct Meter @ x1) returns U64 @ x0"
    TWO_RO_ARRAYS = "memory (a : roArray U64 @ x0 length 2) (b : roArray U64 @ x1 length 2) returns U64 @ x0"
    TWO_RW_ARRAYS = "memory (a : rwArray U64 @ x0 length 2) (b : rwArray U64 @ x1 length 2) returns void"
    RW_RO_ARRAYS = "memory (a : rwArray U64 @ x0 length 2) (b : roArray U64 @ x1 length 2) returns void"
    RO_STRUCT_AND_RO_ARR = METER + "memory (c : roStruct Meter @ x0) (d : roArray U64 @ x1 length 2) returns U64 @ x0"
    RW_STRUCT_AND_RO_ARR = METER + "memory (c : rwStruct Meter @ x0) (d : roArray U64 @ x1 length 2) returns U64 @ x0"
    RO_STRUCT_AND_RW_ARR = METER + "memory (c : roStruct Meter @ x0) (d : rwArray U64 @ x1 length 2) returns void"
    CALLER_AND_LOCAL_AND_ARR = METER + "memory (c : rwStruct Meter @ x0) (l : rwStruct Meter @ x1) (d : roArray U64 @ x2 length n) (n : U64 @ x3) returns void"
    CALLER_LONGS_LOCAL_AND_FIELD_ARR = (
        LONGS + METER +
        "memory (v : roStruct Longs @ x0) (l : rwStruct Meter @ x1) (d : roArray U64 @ v.data length v.len) returns void"
    )
    LOCAL_FIELD_ARR = LONGS + "memory (v : roStruct Longs @ x0) (d : roArray U64 @ v.data length 2) returns U64 @ x0"
    LOCAL_FIELD_LEN = LONGS + "memory (v : roStruct Longs @ x0) (d : roArray U64 @ x1 length v.len) returns U64 @ x0"

    def refused(self, source, words, callees, *parts, fn="caller"):
        with self.assertRaises((Exception, SystemExit)) as stop:
            multi_caller(source, words, callees, fn=fn)
        for part in parts:
            self.assertIn(part, str(stop.exception))

    def test_goal_a_local_struct_with_caller_array_and_caller_struct(self):
        # 1) Local outStruct + caller rwArray (fixed length) in one call.
        out_and_arr = METER + "memory (c : outStruct Meter @ x0) (a : rwArray U64 @ x1 length 2) returns void"
        src1 = "memory (a : rwArray U64 @ x1 length 2) returns U64 @ x0\n  stack 32 calls fill_a"
        words1 = {
            "fill_a": (RET,),
            "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "fill_a"), 0xF9400BE0, 0xA8C27BFD, RET),
        }
        out1 = multi_caller(src1, words1, {"fill_a": out_and_arr})
        for tok in ("import CertiFFI.Card.Entry.CallSafety.MemoryCallRows", "Now.callLocalRows",
                    "[Owner.stack 16] [Owner.obj 0]", "Hand.onStack", "HandRows.whole", "written_rows", "written_local", "slots1.addX"):
            self.assertIn(tok, out1)

        # 2) Caller struct + local struct + caller array (length in register) in one call.
        src2 = METER + "memory (c : rwStruct Meter @ x0) (d : roArray U64 @ x2 length n) (n : U64 @ x3) returns U64 @ x0\n  stack 48 calls tri"
        words2 = {
            "tri": (RET,),
            # stp x29,x30,[sp,#-48]!; stp x3,x3,[sp,#32]; add x1,sp,#32; bl tri; ldr x0,[sp,#32]; ldp x29,x30,[sp],#48; ret
            "caller": (0xA9BD7BFD, 0xA9020FE3, 0x910083E1, ("bl", "tri"), 0xF94013E0, 0xA8C37BFD, RET),
        }
        out2 = multi_caller(src2, words2, {"tri": self.CALLER_AND_LOCAL_AND_ARR})
        for tok in ("Now.callLocalRows", "[Owner.obj 0, Owner.stack 32] [Owner.obj 1]", "have to_c :=", "Hand.onStack", "HandRows.whole"):
            self.assertIn(tok, out2)

        # 3) Caller struct + local struct + caller array behind caller struct field (v.data / v.len).
        src3 = self.LONGS + "memory (v : roStruct Longs @ x0) (d : roArray U64 @ v.data length v.len) (val : U64 @ x2) returns U64 @ x0\n  stack 48 calls tri_f"
        words3 = {
            "tri_f": (RET,),
            # stp x29,x30,[sp,#-48]!; stp x2,x2,[sp,#32]; add x1,sp,#32; bl tri_f; ldr x0,[sp,#32]; ldp x29,x30,[sp],#48; ret
            "caller": (0xA9BD7BFD, 0xA9020BE2, 0x910083E1, ("bl", "tri_f"), 0xF94013E0, 0xA8C37BFD, RET),
        }
        out3 = multi_caller(src3, words3, {"tri_f": self.CALLER_LONGS_LOCAL_AND_FIELD_ARR})
        for tok in ("Now.callLocalRows", "[Owner.obj 0, Owner.stack 32] [Owner.obj 1]", "have to_v :=", "count_stored to_v.given", "Hand.onStack"):
            self.assertIn(tok, out3)

    def test_goal_b_local_fixed_arrays_read_write_and_narrow_sizes(self):
        # 1) Local roArray U64 length 2, caller also reads element 1 after the call (kept by rest.keepSlots).
        src_ro = METER + "memory (c : roStruct Meter @ x0) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 48 calls psum"
        words_ro = {
            "psum": (0xAA1F03E0, RET),
            # stp x29,x30,[sp,#-48]!; stp x1,x2,[sp,#32]; add x0,sp,#32; bl psum; ldr x1,[sp,#40]; add x0,x0,x1; ldp x29,x30,[sp],#48; ret
            "caller": (0xA9BD7BFD, 0xA9020BE1, 0x910083E0, ("bl", "psum"), 0xF94017E1, 0x8B010000, 0xA8C37BFD, RET),
        }
        out_ro = multi_caller(src_ro, words_ro, {"psum": self.PAIR_SUM})
        for tok in ("Now.callLocalRows", "[] [Owner.stack 32]", "HandRows.onStack", "slots.words_consX", "slots.words_nil 48 8", "rest.keepSlots"):
            self.assertIn(tok, out_ro)
        self.assertNotIn("written_local_row", out_ro)

        # 2) Local rwArray U64 length 2, caller reads both elements after the call.
        src_rw = METER + "memory (c : roStruct Meter @ x0) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 48 calls fold"
        words_rw = {
            "fold": (RET,),
            "caller": (0xA9BD7BFD, 0xA9020BE1, 0x910083E0, ("bl", "fold"), 0xF94013E0, 0xF94017E1, 0x8B010000, 0xA8C37BFD, RET),
        }
        out_rw = multi_caller(src_rw, words_rw, {"fold": self.FOLD})
        for tok in ("Now.callLocalRows", "HandRows.onStack", "written_local_row", "slots1.addRowX", ".a.getD 0 0#64", ".a.getD 1 0#64"):
            self.assertIn(tok, out_rw)

        # 3) Local rwArray U32 / U16 / U8 length 2.
        # U32: str w1,[sp,#16] (0xB90013E1); str w2,[sp,#20] (0xB90017E2); add x0,sp,#16; bl f32; ldr w0,[sp,#16] (0xB94013E0)
        src32 = METER + "memory (c : roStruct Meter @ x4) (a : U32 @ x1) (b : U32 @ x2) returns U64 @ x0\n  stack 32 calls f32"
        out32 = multi_caller(src32, {"f32": (RET,), "caller": (0xA9BE7BFD, 0xB90013E1, 0xB90017E2, 0x910043E0, ("bl", "f32"), 0xB94013E0, 0xA8C27BFD, RET)}, {"f32": self.FOLD32})
        for tok in ("slots.words_consW", "slots.words_nil 24 4", "slots1.addRowW", ".a.getD 0 0#32"):
            self.assertIn(tok, out32)
        # U16: strh w1,[sp,#16] (0x790023E1); strh w2,[sp,#18] (0x790027E2); add x0,sp,#16; bl f16; ldrh w0,[sp,#16] (0x794023E0)
        src16 = METER + "memory (c : roStruct Meter @ x4) (a : U32 @ x1) (b : U32 @ x2) returns U64 @ x0\n  stack 32 calls f16"
        out16 = multi_caller(src16, {"f16": (RET,), "caller": (0xA9BE7BFD, 0x790023E1, 0x790027E2, 0x910043E0, ("bl", "f16"), 0x794023E0, 0xA8C27BFD, RET)}, {"f16": self.FOLD16})
        for tok in ("slots.words_consH", "slots.words_nil 20 2", "slots1.addRowH", ".a.getD 0 0#16"):
            self.assertIn(tok, out16)
        # U8: strb w1,[sp,#16] (0x390043E1); strb w2,[sp,#17] (0x390047E2); add x0,sp,#16; bl f8; ldrb w0,[sp,#16] (0x394043E0)
        src8 = METER + "memory (c : roStruct Meter @ x4) (a : U32 @ x1) (b : U32 @ x2) returns U64 @ x0\n  stack 32 calls f8"
        out8 = multi_caller(src8, {"f8": (RET,), "caller": (0xA9BE7BFD, 0x390043E1, 0x390047E2, 0x910043E0, ("bl", "f8"), 0x394043E0, 0xA8C27BFD, RET)}, {"f8": self.FOLD8})
        for tok in ("slots.words_consB", "slots.words_nil 18 1", "slots1.addRowB", ".a.getD 0 0#8"):
            self.assertIn(tok, out8)

        # 4) Local rwStruct + local roArray (apart) in the same call.
        src_both = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 48 calls both_loc"
        # stp x29,x30,[sp,#-48]!; stp x1,x2,[sp,#16]; stp x1,x2,[sp,#32]; add x0,sp,#16; add x1,sp,#32; bl both_loc; ldr x1,[sp,#16]; add x0,x0,x1; ldp x29,x30,[sp],#48; ret
        words_both = {"both_loc": (0xAA1F03E0, RET), "caller": (0xA9BD7BFD, 0xA9010BE1, 0xA9020BE1, 0x910043E0, 0x910083E1, ("bl", "both_loc"), 0xF9400BE1, 0x8B010000, 0xA8C37BFD, RET)}
        out_both = multi_caller(src_both, words_both, {"both_loc": self.RW_STRUCT_AND_RO_ARR})
        for tok in ("Now.callLocalRows", "[Owner.stack 16] [Owner.stack 32]", "Hand.onStack", "HandRows.onStack", "written_local"):
            self.assertIn(tok, out_both)

    def test_overlapping_readonly_local_areas_allowed(self):
        # 1) Same local roStruct handed twice (callee has NO arrays -> still uses Now.callLocalRows and imports MemoryCallRows).
        src_s = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 32 calls two_ro"
        words_s = {"two_ro": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE1, 0x910043E0, 0x910043E1, ("bl", "two_ro"), 0xA8C27BFD, RET)}
        out_s = multi_caller(src_s, words_s, {"two_ro": self.TWO_RO_METERS})
        for tok in ("import CertiFFI.Card.Entry.CallSafety.MemoryCallRows", "Now.callLocalRows", "[Owner.stack 16, Owner.stack 16] []"):
            self.assertIn(tok, out_s)

        # 2) Same local roArray handed twice.
        src_a = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 32 calls two_a"
        words_a = {"two_a": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE1, 0x910043E0, 0x910043E1, ("bl", "two_a"), 0xA8C27BFD, RET)}
        out_a = multi_caller(src_a, words_a, {"two_a": self.TWO_RO_ARRAYS})
        for tok in ("Now.callLocalRows", "[] [Owner.stack 16, Owner.stack 16]", "HandRows.onStack"):
            self.assertIn(tok, out_a)

        # 3) Overlapping local roStruct and local roArray.
        src_sa = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 32 calls ro_sa"
        words_sa = {"ro_sa": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE1, 0x910043E0, 0x910043E1, ("bl", "ro_sa"), 0xA8C27BFD, RET)}
        out_sa = multi_caller(src_sa, words_sa, {"ro_sa": self.RO_STRUCT_AND_RO_ARR})
        for tok in ("Now.callLocalRows", "[Owner.stack 16] [Owner.stack 16]", "Hand.onStack", "HandRows.onStack"):
            self.assertIn(tok, out_sa)

    def test_refuse_local_array_and_local_struct_array_errors(self):
        # 1) Local array whose length stands in a struct field.
        src_flen = self.LONGS + "memory (v : roStruct Longs @ x0) (a : U64 @ x2) returns U64 @ x0\n  stack 32 calls flen"
        words_flen = {"flen": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE2, 0x910043E1, ("bl", "flen"), 0xA8C27BFD, RET)}
        self.refused(src_flen, words_flen, {"flen": self.LOCAL_FIELD_LEN}, "stands in v.len", "Only a local array of fixed length is supported yet")

        # 2) Callee array behind a field of a local struct.
        src_lfa = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 32 calls lfa"
        words_lfa = {"lfa": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE1, 0x910043E0, ("bl", "lfa"), 0xA8C27BFD, RET)}
        self.refused(src_lfa, words_lfa, {"lfa": self.LOCAL_FIELD_ARR}, "behind a field of the local struct v")

        # 3) Callee caller-array whose length stands in a local struct field.
        src_lfl = "memory (d : roArray U64 @ x1 length 2) (a : U64 @ x2) returns U64 @ x0\n  stack 32 calls lfl"
        words_lfl = {"lfl": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xA9010BE2, 0x910043E0, ("bl", "lfl"), 0xA8C27BFD, RET)}
        self.refused(src_lfl, words_lfl, {"lfl": self.LOCAL_FIELD_LEN}, "stands in the local struct v")

        # 4) Unwritten local array (both roArray and rwArray).
        src_unw = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) returns U64 @ x0\n  stack 32 calls psum"
        self.refused(src_unw, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "element 0", "not written before the call")
        src_unw_rw = METER + "memory (c : rwStruct Meter @ x4) (a : U64 @ x1) returns void\n  stack 32 calls fold"
        self.refused(src_unw_rw, {"fold": (RET,), "caller": (0xA9BE7BFD, 0x910043E0, ("bl", "fold"), 0xA8C27BFD, RET)},
                     {"fold": self.FOLD}, "element 0", "not written before the call")

        # 5) Partially written local array (element 0 written, element 1 unwritten).
        self.refused(src_unw, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "element 1", "not written before the call")

        # 6) Mismatched slot size covering element (32-bit store for 64-bit element, and 64-bit store for 32-bit element).
        # str w1,[sp,#16] (0xB90013E1); str x1,[sp,#24] (0xF9000FE1)
        self.refused(src_unw, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xB90013E1, 0xF9000FE1, 0x910043E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "64-bit element 0 is covered by a 32-bit stack slot")
        src_m32 = METER + "memory (c : rwStruct Meter @ x4) (a : U64 @ x1) returns void\n  stack 32 calls f32"
        self.refused(src_m32, {"f32": (RET,), "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E0, ("bl", "f32"), 0xA8C27BFD, RET)},
                     {"f32": self.FOLD32}, "32-bit element 0 is covered by a 64-bit stack slot")

        # 7) Local array element holding a pointer (caller struct pointer stored on stack).
        src_ptr = METER + "memory (c : roStruct Meter @ x0) (a : U64 @ x1) returns U64 @ x0\n  stack 32 calls psum"
        # stp x29,x30,[sp,#-32]!; str x0,[sp,#16] (0xF9000BE0); str x1,[sp,#24] (0xF9000FE1); add x0,sp,#16; bl psum; ldp; ret
        self.refused(src_ptr, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xF9000BE0, 0xF9000FE1, 0x910043E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "element 0 holds a pointer")

        # 8) Local array below sp, beyond declared stack, wrong alignment, overlapping saved register.
        src48 = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 48 calls psum"
        # Below sp: stp x29,x30,[sp,#-32]! (sp=16); sub x0,sp,#8 (k=8 < 16)
        self.refused(src48, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0xD10023E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "reaches below sp")
        # Beyond stack: stack 32, sp=0, add x0,sp,#24 -> bytes 24..40 > 32
        self.refused(src_unw, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BE7BFD, 0x910063E0, ("bl", "psum"), 0xA8C27BFD, RET)},
                     {"psum": self.PAIR_SUM}, "reaches beyond the declared stack")
        # Wrong alignment: add x0,sp,#20 (not multiple of 8)
        self.refused(src48, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BD7BFD, 0x910053E0, ("bl", "psum"), 0xA8C37BFD, RET)},
                     {"psum": self.PAIR_SUM}, "wrong alignment for 8-byte elements")
        # Overlaps saved register: x29/x30 at sp+0..16, add x0,sp,#8 (0x910023E0)
        self.refused(src48, {"psum": (0xAA1F03E0, RET), "caller": (0xA9BD7BFD, 0x910023E0, ("bl", "psum"), 0xA8C37BFD, RET)},
                     {"psum": self.PAIR_SUM}, "overlaps saved register")

        # 9) Overlapping local areas when at least one is written:
        # 9a) Same local rwArray handed twice.
        src_dup = METER + "memory (c : rwStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns void\n  stack 32 calls two_w"
        words_dup = {"two_w": (RET,), "caller": (0xA9BE7BFD, 0xA9010BE1, 0x910043E0, 0x910043E1, ("bl", "two_w"), 0xA8C27BFD, RET)}
        self.refused(src_dup, words_dup, {"two_w": self.TWO_RW_ARRAYS}, "same local array", "at least one is written")
        # 9b) Overlapping rwArray and roArray (16..32 and 24..40).
        src_ov = METER + "memory (c : rwStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns void\n  stack 48 calls rw_ro"
        # stp x29,x30,[sp,#-48]!; str x1,[sp,#16]; str x2,[sp,#24]; str x1,[sp,#32] (0xF90013E1); add x0,sp,#16; add x1,sp,#24; bl rw_ro; ldp; ret
        words_ov = {"rw_ro": (RET,), "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE2, 0xF90013E1, 0x910043E0, 0x910063E1, ("bl", "rw_ro"), 0xA8C37BFD, RET)}
        self.refused(src_ov, words_ov, {"rw_ro": self.RW_RO_ARRAYS}, "overlapping local array", "at least one is written")
        # 9c) Overlapping rwStruct and roArray.
        src_ov_sa = METER + "memory (c : roStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns U64 @ x0\n  stack 48 calls rw_sa"
        words_ov_sa = {"rw_sa": (0xAA1F03E0, RET), "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE2, 0xF90013E1, 0x910043E0, 0x910063E1, ("bl", "rw_sa"), 0xA8C37BFD, RET)}
        self.refused(src_ov_sa, words_ov_sa, {"rw_sa": self.RW_STRUCT_AND_RO_ARR}, "overlapping local struct", "local array", "at least one is written")
        # 9d) Overlapping roStruct and rwArray.
        src_ov_as = METER + "memory (c : rwStruct Meter @ x4) (a : U64 @ x1) (b : U64 @ x2) returns void\n  stack 48 calls ro_wa"
        words_ov_as = {"ro_wa": (RET,), "caller": (0xA9BD7BFD, 0xF9000BE1, 0xF9000FE2, 0xF90013E1, 0x910043E0, 0x910063E1, ("bl", "ro_wa"), 0xA8C37BFD, RET)}
        self.refused(src_ov_as, words_ov_as, {"ro_wa": self.RO_STRUCT_AND_RW_ARR}, "overlapping local struct", "local array", "at least one is written")



OUT_SPLIT = "memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns void"
OUT_MARK = "memory (t : outArray U8 @ x0 length 2) (a : U32 @ x1) (b : U32 @ x2) returns void"
OUT_SPREAD = "memory (a : outArray U64 @ x0 length n) (n : U64 @ x1) (x : U64 @ x2) returns void"
OUT_LEVEL8 = "memory (a : outArray U64 @ x0 length 8) (x : U64 @ x1) returns void"
OUT_LEVEL20 = "memory (a : outArray U64 @ x0 length 20) (x : U64 @ x1) returns void"
OUT_17 = "memory (a : outArray U64 @ x0 length 17) (x : U64 @ x1) returns void"
RO_PAIR = "memory (a : roArray U64 @ x0 length 2) returns U64 @ x0"
RW_PAIR = "memory (a : rwArray U64 @ x0 length 2) (x : U64 @ x1) returns void"


class OutArrayTests(unittest.TestCase):
    SPLIT_W = (0xF9000001, 0xF9000401, RET)                 # str x1,[x0]; str x1,[x0,#8]; ret
    MARK_W = (0x39000001, 0x39000402, RET)                  # strb w1,[x0]; strb w2,[x0,#1]; ret
    SPREAD_W = (0xB40000A1, 0x8B010C01, 0xF8008402, 0xEB01001F, 0x54FFFFC1, RET)
    LEVEL8_W = (0xD2800002, 0xD503201F, 0xF8227801, 0x91000442, 0xF100205F, 0x54FFFFA1, RET)

    def refused_leaf(self, source, words, *parts, cuts=()):
        with self.assertRaises(memory_ways.Gap) as stop:
            ways(source, words, cuts=cuts)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def refused_call(self, source, words, callees, *parts, cuts=()):
        with self.assertRaises(memory_ways.Gap) as stop:
            multi_caller(source, words, callees, cuts=cuts)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def test_leaf_out_array_goal_a_single_stp_overwrite_and_branches(self):
        # Single stores in U64 and U8, result as fixed-length list literal.
        out = ways(OUT_SPLIT, self.SPLIT_W)
        self.assertIn("store_a", out)
        self.assertIn("finish_fill", out)
        self.assertIn("a := [x1, x1]", out)
        self.assertNotIn("load_a", out)
        out_u8 = ways(OUT_MARK, self.MARK_W)
        self.assertIn("store_t", out_u8)
        self.assertIn("finish_fill", out_u8)
        self.assertNotIn("load_t", out_u8)
        # Overwrite an already-written element and pair store (stp).
        out_ov = ways(OUT_SPLIT, (0xF9000001, 0xF9000001, 0xF9000401, RET))
        self.assertIn("pickFillArray", out_ov)
        self.assertIn("finish_fill", out_ov)
        out_stp = ways(OUT_SPLIT, (0xA9000401, RET))
        self.assertIn("store_a_two", out_stp)
        self.assertIn("finish_fill", out_stp)
        # Two branches write elements in opposite order and meet at a cut.
        out_br = ways(OUT_SPLIT, (0xB4000081, 0xF9000001, 0xF9000401, 0x14000003, 0xF9000401, 0xF9000001, RET), cuts=(6,))
        self.assertIn("pick_f_a", out_br)
        self.assertIn("finish_fill", out_br)

    def test_leaf_out_array_refusals(self):
        # Missing element at return is refused with its element number.
        self.refused_leaf(OUT_SPLIT, (0xF9000001, RET), "element 1 of outArray `a` has not been written on this path")
        self.refused_leaf(OUT_SPLIT, (0xF9000401, RET), "element 0 of outArray `a` has not been written on this path")
        # Missing element on one branch.
        self.refused_leaf(OUT_SPLIT, (0xF9000001, 0xB4000041, 0xF9000401, RET),
                          "element 1 of outArray `a` has not been written on this path")
        # Load from outArray before writing.
        self.refused_leaf(OUT_SPLIT, (0xF9400002, 0xF9000001, 0xF9000401, RET),
                          "cannot load from a: a is an outArray (write-only, no read permission)")
        # Load from outArray AFTER writing that very element now succeeds.
        out_read = ways(OUT_SPLIT, (0xF9000001, 0xF9400002, 0xF9000401, RET))
        self.assertIn("load_a", out_read)
        # Fixed length > 16 without a loop is refused.
        self.refused_leaf(OUT_17, (RET,), "at most 16 elements")

    def test_caller_out_array_rw_array_local_and_refusals(self):
        # 1) Caller outArray -> callee outArray.
        src_out = "memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 16 calls split"
        words_pass = {"split": self.SPLIT_W, "caller": (0xA9BF7BFD, ("bl", "split"), 0xA8C17BFD, RET)}
        out1 = multi_caller(src_out, words_pass, {"split": OUT_SPLIT})
        self.assertIn("HandRows.fill", out1)
        self.assertIn("written_fill_array", out1)
        self.assertIn("finish_fill", out1)
        # 2) Caller rwArray -> callee outArray.
        src_rw = "memory (a : rwArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 16 calls split"
        out2 = multi_caller(src_rw, words_pass, {"split": OUT_SPLIT})
        self.assertIn("HandRows.whole", out2)
        self.assertIn("written_rows", out2)
        # 3) Unwritten local array -> callee outArray.
        src_loc = METER + "memory (c : rwStruct Meter @ x4) (x : U64 @ x1) returns U64 @ x0\n  stack 48 calls split"
        words_loc = {"split": self.SPLIT_W, "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "split"), 0xF9400BE0, 0xA8C37BFD, RET)}
        out3 = multi_caller(src_loc, words_loc, {"split": OUT_SPLIT})
        self.assertIn("HandRows.onStackFill", out3)
        self.assertIn("written_local_row", out3)
        self.assertIn("slots1.addRowX", out3)
        # 4) Partially-written local array -> callee outArray: old slots forgotten, new elements remembered.
        words_part = {
            "split": self.SPLIT_W,
            "caller": (0xA9BD7BFD, 0xF9000BE1, 0xB9001BE1, 0x910043E0, ("bl", "split"), 0xF9400BE0, 0xF9400FE2, 0x8B020000, 0xA8C37BFD, RET),
        }
        out4 = multi_caller(src_loc, words_part, {"split": OUT_SPLIT})
        self.assertIn("HandRows.onStackFill", out4)
        self.assertIn("rest.keepSlots", out4)
        self.assertIn("written_local_row", out4)
        # 5) Unwritten local array filled by outArray callee, then passed to roArray callee.
        src_chain = METER + "memory (c : rwStruct Meter @ x4) (x : U64 @ x1) returns U64 @ x0\n  stack 48 calls split, psum"
        words_chain = {
            "split": self.SPLIT_W,
            "psum": (0xF9400001, 0xF9400402, 0x8B020020, RET),
            "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "split"), 0x910043E0, ("bl", "psum"), 0xA8C37BFD, RET),
        }
        out5 = multi_caller(src_chain, words_chain, {"split": OUT_SPLIT, "psum": RO_PAIR})
        self.assertIn("HandRows.onStackFill", out5)
        self.assertIn("HandRows.onStack ", out5)
        # 6) Refusal: caller outArray -> callee roArray or rwArray (even after filling via callee outArray).
        self.refused_call("memory (a : outArray U64 @ x0 length 2) returns U64 @ x0\n  stack 16 calls psum",
                          {"psum": (0xF9400000, RET), "caller": (0xA9BF7BFD, ("bl", "psum"), 0xA8C17BFD, RET)},
                          {"psum": RO_PAIR}, "An outArray has no read permission")
        self.refused_call("memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 16 calls rwp",
                          {"rwp": self.SPLIT_W, "caller": (0xA9BF7BFD, ("bl", "rwp"), 0xA8C17BFD, RET)},
                          {"rwp": RW_PAIR}, "An outArray has no read permission")
        # 7) Refusal: caller roArray -> callee outArray.
        words_ro = {"split": self.SPLIT_W, "caller": (0xA9BF7BFD, ("bl", "split"), 0xD2800000, 0xA8C17BFD, RET)}
        self.refused_call("memory (a : roArray U64 @ x0 length 2) (x : U64 @ x1) returns U64 @ x0\n  stack 16 calls split",
                          words_ro, {"split": OUT_SPLIT}, "writes its", "rwArray")
        # 8) Refusal: local array -> dynamic-length outArray callee.
        src_dyn_loc = METER + "memory (c : rwStruct Meter @ x4) (n : U64 @ x1) (x : U64 @ x2) returns void\n  stack 48 calls spread"
        words_dyn_loc = {"spread": self.SPREAD_W, "caller": (0xA9BD7BFD, 0x910043E0, ("bl", "spread"), 0xA8C37BFD, RET)}
        self.refused_call(src_dyn_loc, words_dyn_loc, {"spread": OUT_SPREAD}, "Only a local array of fixed length is supported yet")
        # 9) Refusal: caller outArray length mismatch.
        self.refused_call("memory (a : outArray U64 @ x0 length 3) (x : U64 @ x1) returns void\n  stack 16 calls split",
                          words_pass, {"split": OUT_SPLIT}, "expects 2 elements")

    def test_goal_b_sequential_loops_and_refusals(self):
        # Dynamic-length strPost loop from 0 (spread).
        out_sp = ways(OUT_SPREAD, self.SPREAD_W, cuts=(2,))
        self.assertIn("prefixObj", out_sp)
        self.assertIn("storePrefix", out_sp)
        self.assertIn("finishPrefix", out_sp)
        self.assertIn("full_a", out_sp)
        self.assertIn("atEnd2", out_sp)
        # Fixed-length strReg loop from 0: length 8 and length 20 (> 16 has no limit with a loop).
        out_l8 = ways(OUT_LEVEL8, self.LEVEL8_W, cuts=(2,))
        self.assertIn("prefixObj", out_l8)
        self.assertIn("finishPrefix", out_l8)
        level20_w = (0xD2800002, 0xD503201F, 0xF8227801, 0x91000442, 0xF100505F, 0x54FFFFA1, RET)
        out_l20 = ways(OUT_LEVEL20, level20_w, cuts=(2,))
        self.assertIn("prefixObj", out_l20)
        # Narrow element loops: strbReg (U8), strhReg (U16), strReg (U32).
        for elem, store_w in (("U8", 0x38226801), ("U16", 0x78227801), ("U32", 0xB8227801)):
            with self.subTest(elem=elem):
                src_e = f"memory (a : outArray {elem} @ x0 length 8) (x : U32 @ x1) returns void"
                w_e = (0xD2800002, 0xD503201F, store_w, 0x91000442, 0xF100205F, 0x54FFFFA1, RET)
                self.assertIn("storePrefix", ways(src_e, w_e, cuts=(2,)))
        # Refusals for non-sequential loops:
        # a) Starts at 1 instead of 0.
        self.refused_leaf(OUT_LEVEL8, (0xD2800022, 0xD503201F, 0xF8227801, 0x91000442, 0xF100205F, 0x54FFFFA1, RET),
                          "starts at 1#64 instead of element 0", cuts=(2,))
        # b) Steps by 2 instead of +1.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xF8227801, 0x91000842, 0xF100205F, 0x54FFFFA1, RET),
                          "instead of +1", cuts=(2,))
        # c) Goes backwards (sub #1).
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xF8227801, 0xD1000442, 0xF100205F, 0x54FFFFA1, RET),
                          "instead of +1", cuts=(2,))
        # d) Writes two elements in one round.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xF8227801, 0x91000443, 0xF8237801, 0x91000842, 0xF100205F, 0x54FFFF61, RET),
                          "writes multiple elements", cuts=(2,))
        # e) Writes at constant index 0 inside a loop.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xF9000001, 0x91000442, 0xF100205F, 0x54FFFFA1, RET),
                          "constant index 0", cuts=(2,))
        # f) Branch skips the store while advancing the index.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xB4000041, 0xF8227801, 0x91000442, 0xF100205F, 0x54FFFF81, RET),
                          "advances the index without writing an element", cuts=(2,))
        # g) Pair store (stp) inside a loop.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xA8810401, 0x91000442, 0xF100205F, 0x54FFFFA1, RET),
                          "pair store (stp)", cuts=(2,))
        # h) Load from outArray inside a loop.
        self.refused_leaf(OUT_LEVEL8, (0xD2800002, 0xD503201F, 0xF8627803, 0xF8227801, 0x91000442, 0xF100205F, 0x54FFFF81, RET),
                          "cannot load from a: a is an outArray", cuts=(2,))
        # i) Non-loop dynamic outArray writing element 1 before element 0.
        self.refused_leaf(OUT_SPREAD, (0xF9000402, RET), "must be written sequentially from element 0")

class UnseenCombinationRefusalTests(unittest.TestCase):
    """Step 7: combinations neither branch built must be refused with a clear sentence."""

    @staticmethod
    def _b(rel_words):
        return 0x14000000 | (rel_words & 0x03FFFFFF)

    def refused_call(self, source, words, callees, *parts, fn="caller"):
        with self.assertRaises((memory_ways.Gap, SystemExit)) as stop:
            multi_caller(source, words, callees, fn=fn)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def test_jump_in_function_with_out_struct_refused(self):
        # Caller has outStruct Meter and tail-jumps into plain restart (rwStruct Meter).
        src = METER + "memory (c : outStruct Meter @ x0) (limit : U64 @ x1) returns void\n  stack 0 calls restart"
        words = {"restart": (0xF900001F, RET), "caller": (self._b(-2),)}
        self.refused_call(src, words, {"restart": RESTART}, "a jump at the end into restart in a function with outStruct or outArray")

    def test_jump_in_function_with_out_array_refused(self):
        # Caller has outArray and tail-jumps into a callee.
        rw_pair = "memory (a : rwArray U64 @ x0 length 2) (x : U64 @ x1) returns void"
        src = "memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 0 calls fill2"
        words = {"fill2": (0xF9000001, 0xF9000401, RET), "caller": (self._b(-3),)}
        self.refused_call(src, words, {"fill2": rw_pair}, "a jump at the end into fill2 in a function with outStruct or outArray")

    def test_jump_to_callee_with_out_struct_refused(self):
        # Plain caller (rwStruct Meter) tail-jumps into outStruct callee `start`.
        src = METER + "memory (c : rwStruct Meter @ x0) (limit : U64 @ x1) returns void\n  stack 0 calls start"
        words = {"start": (0xF900001F, 0xF9000401, RET), "caller": (self._b(-3),)}
        self.refused_call(src, words, {"start": OUT_METER}, "a jump at the end into start, which has outStruct or outArray")

    def test_jump_to_callee_with_out_array_refused(self):
        # Plain caller (rwArray) tail-jumps into outArray callee `split`.
        src = "memory (a : rwArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 0 calls split"
        words = {"split": (0xF9000001, 0xF9000401, RET), "caller": (self._b(-3),)}
        self.refused_call(src, words, {"split": OUT_SPLIT}, "a jump at the end into split, which has outStruct or outArray")

    def test_jump_together_with_local_struct_refused(self):
        # Function passes a local struct to `bl helper`, restores its frame, then tail-jumps to `tail`.
        # Layout: helper (2 words, @0), tail (2 words, @2), caller (@4):
        #   0: stp x29, x30, [sp, #-48]!  (0xA9BD7BFD)
        #   1: str x19, [sp, #32]         (0xF90013F3)
        #   2: mov x19, x0                (0xAA0003F3)
        #   3: str xzr, [sp, #16]         (0xF9000BFF)
        #   4: str x1, [sp, #24]          (0xF9000FE1)
        #   5: add x0, sp, #16            (0x910043E0)
        #   6: bl helper
        #   7: mov x0, x19                (0xAA1303E0)
        #   8: ldr x19, [sp, #32]         (0xF94013F3)
        #   9: ldp x29, x30, [sp], #48    (0xA8C37BFD)
        #  10: b tail (at global word 2; current global word 14 -> rel = -12)
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 48 calls helper, tail"
        words = {
            "helper": (0xF900001F, RET),
            "tail": (0xF900001F, RET),
            "caller": (0xA9BD7BFD, 0xF90013F3, 0xAA0003F3, 0xF9000BFF, 0xF9000FE1,
                       0x910043E0, ("bl", "helper"), 0xAA1303E0, 0xF94013F3, 0xA8C37BFD, self._b(-12)),
        }
        self.refused_call(src, words, {"helper": RESTART, "tail": RESTART},
                          "a jump at the end into tail together with a local struct or local array")

    def test_jump_together_with_local_array_refused(self):
        # Function passes a local array to `bl sum2`, restores its frame, then tail-jumps to `tail`.
        ro_pair = "memory (a : roArray U64 @ x0 length 2) returns U64 @ x0"
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 48 calls sum2, tail"
        words = {
            "sum2": (0xF9400000, RET),
            "tail": (0xF900001F, RET),
            "caller": (0xA9BD7BFD, 0xF90013F3, 0xAA0003F3, 0xF9000BE1, 0xF9000FE1,
                       0x910043E0, ("bl", "sum2"), 0xAA1303E0, 0xF94013F3, 0xA8C37BFD, self._b(-12)),
        }
        self.refused_call(src, words, {"sum2": ro_pair, "tail": RESTART},
                          "a jump at the end into tail together with a local struct or local array")

    def test_c_int_length_of_local_array_refused(self):
        # Local array handed to a callee whose array length is a C int in a register (I32, U32, I64) or signed struct field.
        for ty in ("I32", "U32", "I64"):
            with self.subTest(ty=ty):
                callee_src = f"memory (a : roArray U64 @ x0 length n) (n : {ty} @ x1) returns U64 @ x0"
                src = METER + "memory (c : roStruct Meter @ x0) (x : U64 @ x1) returns U64 @ x0\n  stack 32 calls sum_n"
                words = {
                    "sum_n": (0xF9400000, RET),
                    "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E0, 0xD2800021, ("bl", "sum_n"), 0xA8C27BFD, RET),
                }
                self.refused_call(src, words, {"sum_n": callee_src},
                                  "whose length is in a register. Only a local array of fixed length is supported yet")
        sbox = "struct SBox size 8 align 4 [n : I32 @ 0]\n"
        callee_s = sbox + "memory (b : roStruct SBox @ x0) (a : roArray U64 @ x1 length b.n) returns U64 @ x0"
        src_s = sbox + "memory (b : roStruct SBox @ x0) (x : U64 @ x1) returns U64 @ x0\n  stack 32 calls sum_b"
        words_s = {
            "sum_b": (0xF9400020, RET),
            "caller": (0xA9BE7BFD, 0xF9000BE1, 0x910043E1, ("bl", "sum_b"), 0xA8C27BFD, RET),
        }
        self.refused_call(src_s, words_s, {"sum_b": callee_s},
                          "whose length stands in b.n. Only a local array of fixed length is supported yet")


class ConstantCallTests(unittest.TestCase):
    """Calls together with constants, and two-level calls (text only, no Lean, no gcc)."""

    @staticmethod
    def build_elf(functions, tables):
        """Static ELF with functions (supporting ("bl", name) and ("add_tbl", name)) and read-only tables in one RX segment."""
        import struct
        from tools.open_door.test_check import bl
        from tools.open_door.test_open_door import PAGE, PC
        start, at = {}, 0
        for name, words in functions.items():
            start[name], at = at, at + len(words)
        table_off, cursor = {}, (4 * at + 7) & ~7
        raw_tables = bytearray(cursor - 4 * at)
        for name, raw in tables:
            table_off[name] = cursor
            raw_tables.extend(raw)
            cursor += len(raw)
            pad = (-cursor) & 7
            raw_tables.extend(bytes(pad))
            cursor += pad
        code = bytearray()
        for name, words in functions.items():
            for i, w in enumerate(words):
                if isinstance(w, tuple) and w[0] == "bl":
                    w = bl(start[name] + i, start[w[1]])
                elif isinstance(w, tuple) and w[0] == "add_tbl":
                    # add x1, x1, #table_off (page is PC, same 4 KiB page as the code)
                    w = 0x91000021 | (table_off[w[1]] << 10)
                code.extend(struct.pack("<I", w))
        blob = bytes(code) + bytes(raw_tables)
        names, symbols = b"\0", struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0)
        for name, words in functions.items():
            symbols += struct.pack("<IBBHQQ", len(names), 0x12, 0, 1, PC + 4 * start[name], 4 * len(words))
            names += name.encode() + b"\0"
        for name, raw in tables:
            symbols += struct.pack("<IBBHQQ", len(names), 0x11, 0, 1, PC + table_off[name], len(raw))
            names += name.encode() + b"\0"
        text = PAGE
        sym, strings = text + len(blob), text + len(blob) + len(symbols)
        sections = strings + len(names)
        head = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
            "<HHIQQQIHHHHHH", 2, 183, 1, PC, 64, sections, 0, 64, 56, 1, 64, 4, 3)
        load = struct.pack("<IIQQQQQQ", 1, 5, text, PC, PC, len(blob), len(blob), PAGE)
        row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
        sh = (row(*[0] * 10) + row(0, 1, 6, PC, text, len(blob), 0, 0, 4, 0) +
              row(0, 2, 0, 0, sym, len(symbols), 3, 1, 8, 24) + row(0, 3, 0, 0, strings, len(names), 0, 0, 1, 0))
        return (head + load).ljust(text, b"\0") + blob + symbols + names + sh, {n: PC + o for n, o in table_off.items()}, {n: PC + 4 * s for n, s in start.items()}

    def emit_all(self, functions, tables, specs, target):
        """Write Memory.lean for each function in `specs` (ordered callees first) and return the generated text for `target`."""
        with tempfile.TemporaryDirectory() as d:
            elf, out = pathlib.Path(d) / "p.elf", pathlib.Path(d)
            data, _, _ = self.build_elf(functions, tables)
            elf.write_bytes(data)
            last = None
            for fn, source in specs:
                m = memory.read(source)
                w = memory.Writer(fn, m, source, memory.RULES)
                w.bytes = memory.from_file(elf, fn, m.constants, m.calls)
                maker = memory_ways.maker(elf, fn, [], out, m.calls)
                last = w.text(maker)
                place = out / "OpenDoor" / fn
                place.mkdir(parents=True, exist_ok=True)
                (place / "Memory.lean").write_text(last, encoding="utf-8")
            return last

    PRICE = b"\x03\x00\x0a\x00\x19\x00\x46\x00"
    BONUS = b"\x01\x00\x02\x00\x04\x00\x08\x00"
    STRUCT = "struct Meter size 8 align 4 [kind : U32 @ 0, total : U32 @ 4]\n"
    # h(m): ldr w0, [x0]; and x0, x0, #3; adrp x1, PC; add x1, x1, #price; ldrh w0, [x1, x0, lsl #1]; ret
    H_ONE = (0xB9400000, 0x92400400, 0x90000001, ("add_tbl", "price"), 0x78607820, RET)
    # h2(m): reads tab1 and tab2, adds them
    H_TWO = (0xB9400000, 0x92400400, 0x90000001, ("add_tbl", "tab1"), 0x78607822,
             0x90000001, ("add_tbl", "tab2"), 0x78607820, 0x0B020000, RET)

    @staticmethod
    def call_stub(callee):
        return (0xA9BF7BFD, 0x910003FD, ("bl", callee), 0xA8C17BFD, RET)

    def test_callee_table_missing_in_caller_is_refused(self):
        fns = {"h": self.H_ONE, "f": self.call_stub("h")}
        specs = [
            ("h", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"),
            ("f", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h"),
        ]
        with self.assertRaises(SystemExit) as stop:
            self.emit_all(fns, [("price", self.PRICE)], specs, "f")
        self.assertIn("which is missing behind `constants` here", str(stop.exception))

    def test_callee_table_split_in_two_halves_is_refused(self):
        fns = {"h": self.H_ONE, "f": self.call_stub("h")}
        _, taddr, _ = self.build_elf(fns, [("price", self.PRICE)])
        p = taddr["price"]
        specs = [
            ("h", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"),
            ("f", self.STRUCT + f"memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h constants p1 = {p:#x} : U16 length 2, p2 = {p + 4:#x} : U16 length 2"),
        ]
        with self.assertRaises(SystemExit) as stop:
            self.emit_all(fns, [("price", self.PRICE)], specs, "f")
        self.assertIn("which is missing behind `constants` here", str(stop.exception))

    def test_table_overlapping_callee_code_is_refused(self):
        fns = {"h": self.H_ONE, "f": self.call_stub("h")}
        _, _, faddr = self.build_elf(fns, [("price", self.PRICE)])
        specs = [
            ("h", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"),
            ("f", self.STRUCT + f"memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h constants price : U16 length 4, bad = {faddr['h']:#x} : U32 length 1"),
        ]
        with self.assertRaises(SystemExit) as stop:
            self.emit_all(fns, [("price", self.PRICE)], specs, "f")
        self.assertIn("bad shares bytes with the code of h", str(stop.exception))

    def test_tables_in_another_order_are_accepted(self):
        fns = {"h": self.H_TWO, "f": self.call_stub("h")}
        specs = [
            ("h", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants tab2 : U16 length 4, tab1 : U16 length 4"),
            ("f", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h constants tab1 : U16 length 4, tab2 : U16 length 4"),
        ]
        text = self.emit_all(fns, [("tab1", self.PRICE), ("tab2", self.BONUS)], specs, "f")
        self.assertIn("Now.callWith", text)
        self.assertIn("WorksWith [] 0#64 [tab1_, tab2_] code [OpenDoor.h.code]", text)
        self.assertIn("List.mem_of_getElem? (i := 1) rfl", text)
        self.assertIn("List.mem_of_getElem? (i := 0) rfl", text)

    OUT = "struct Out size 4 align 4 [v : U32 @ 0]\n"
    # f(o, box): keeps o in x19, calls h(box), stores the result in o
    KEEP_OUT = (0xA9BE7BFD, 0xF9000BF3, 0xAA0003F3, 0xAA0103E0, ("bl", "h"), 0xB9000260, 0xF9400BF3, 0xA8C27BFD, RET)
    # g(o, box): reads the table and stores the entry in o
    G_OUT = (0xB9400022, 0x92400442, 0x90000001, ("add_tbl", "price"), 0x78627822, 0xB9000002, RET)
    H_SPEC = STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"
    G_SPEC = STRUCT + OUT + "memory (o : outStruct Out @ x0) (box : roStruct Meter @ x1) returns void constants price : U16 length 4"

    def test_a_table_a_call_and_an_out_struct(self):
        """Behind the call the list of what the function can reach ends with the tables: in `fillObjects`, and in `objects` without an outStruct."""
        two = " constants other : U16 length 4, price : U16 length 4"
        tables = [("price", self.PRICE), ("other", self.BONUS)]
        kept = self.emit_all({"h": self.H_ONE, "f": self.KEEP_OUT}, tables, [("h", self.H_SPEC), ("f", self.STRUCT + self.OUT +
                             "memory (o : outStruct Out @ x0) (box : roStruct Meter @ x1) returns void stack 32 calls h" + two)], "f")
        given = self.emit_all({"g": self.G_OUT, "f": self.call_stub("g")}, tables, [("g", self.G_SPEC), ("f", self.STRUCT + self.OUT +
                              "memory (o : outStruct Out @ x0) (box : roStruct Meter @ x1) returns void stack 16 calls g" + two)], "f")
        plain = self.emit_all({"h": self.H_ONE, "f": self.call_stub("h")}, tables, [("h", self.H_SPEC),
                              ("f", self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h" + two)], "f")
        for text, form, things in ((kept, "fillObjects", 2), (given, "fillObjects", 2), (plain, "objects", 1)):
            with self.subTest(form=form, things=things):
                self.assertIn("Now.callWith", text)
                self.assertIn(f"  simp only [{form}, List.tail, List.mem_cons] at ho", text)
                self.assertIn(f"  rcases ho with {'rfl | ' * (things + 2)}ho\n", text)
                self.assertIn("  · exact holds_other_\n", text)
                self.assertIn("  · exact holds_price_\n", text)
                self.assertIn(f"have holds_price_ := rest.same {things + 1} _ rfl rfl", text)
                head = text[:text.index("namespace")]
                self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryConstantsCall", head)

    def test_a_called_function_with_numbers_only(self):
        """It gets no struct, so there is nothing to hand over: `rfl`, not `⟨rfl⟩`, with and without a struct in the caller."""
        table, number = " constants price : U16 length 4", "memory (kind : U32 @ x0) returns U32 @ x0"
        reads = (0x92400400, 0x90000001, ("add_tbl", "price"), 0x78607820, RET)
        for f in (number, self.STRUCT + number.replace("(kind", "(box : roStruct Meter @ x1) (kind")):
            with self.subTest(f=f):
                text = self.emit_all({"h": reads, "f": self.call_stub("h")}, [("price", self.PRICE)], [("h", number + table), ("f", f + " stack 16 calls h" + table)], "f")
                self.assertIn("(fun v enter => rfl)", text)
                self.assertNotIn("⟨rfl⟩", text)

    def test_a_table_and_a_local_variable_in_one_call_are_refused(self):
        # stp x29, x30, [sp, #-32]!; stp w1, w2, [sp, #16]; add x0, sp, #16; bl h; ldp x29, x30, [sp], #32; ret
        local = (0xA9BE7BFD, 0x29020BE1, 0x910043E0, ("bl", "h"), 0xA8C27BFD, RET)
        spec = "memory (a : U32 @ x1) (b : U32 @ x2) returns U32 @ x0 stack 32 calls h constants price : U16 length 4"
        with self.assertRaises(Exception) as stop:
            self.emit_all({"h": self.H_ONE, "f": local}, [("price", self.PRICE)], [("h", self.H_SPEC), ("f", spec)], "f")
        self.assertIn("h reads a table (price) and gets a struct or an array on the caller's own stack", str(stop.exception))

    def test_two_levels_accepted_and_missing_grandcallee_refused(self):
        fns = {"h": self.H_ONE, "g": self.call_stub("h"), "f": self.call_stub("g")}
        h_spec = self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"
        g_spec = self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 16 calls h constants price : U16 length 4"
        f_good = self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 32 calls g, h constants price : U16 length 4"
        text = self.emit_all(fns, [("price", self.PRICE)], [("h", h_spec), ("g", g_spec), ("f", f_good)], "f")
        self.assertIn("WorksWith [] 0#64 [price_] code [OpenDoor.g.code, OpenDoor.h.code]", text)
        self.assertIn("Loaded plan E [OpenDoor.g.code, OpenDoor.h.code]", text)
        self.assertIn("Now.callWith", text)
        # f names g but not h: refused by paths.reached
        f_missing = self.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 stack 32 calls g constants price : U16 length 4"
        with self.assertRaises(SystemExit) as stop:
            self.emit_all(fns, [("price", self.PRICE)], [("h", h_spec), ("g", g_spec), ("f", f_missing)], "f")
        self.assertIn("f reaches h: add --callee h", str(stop.exception))
        # Also if g's Memory.lean lists `calls h` while g's code does not branch to h, memory_ways refuses directly
        fns_no_bl = {"h": self.H_ONE, "g": (0xB9400000, RET), "f": self.call_stub("g")}
        with tempfile.TemporaryDirectory() as d:
            elf, out = pathlib.Path(d) / "p.elf", pathlib.Path(d)
            data, _, _ = self.build_elf(fns_no_bl, [("price", self.PRICE)])
            elf.write_bytes(data)
            g_m = memory.read(g_spec)
            g_w = memory.Writer("g", g_m, g_spec, memory.RULES)
            g_w.bytes = memory.from_file(elf, "g", g_m.constants, g_m.calls)
            place = out / "OpenDoor" / "g"
            place.mkdir(parents=True)
            (place / "Memory.lean").write_text(g_w.text(), encoding="utf-8")
            f_m = memory.read(f_missing)
            with self.assertRaises(SystemExit) as stop2:
                memory_ways.maker(elf, "f", [], out, f_m.calls)
            self.assertIn("calls g: it calls h, which is missing behind `calls` here", str(stop2.exception))


class BtiNopTests(unittest.TestCase):
    def test_bti_and_nop_do_nothing_and_scalar_default_refuses_bti(self):
        from tools.walk_gen.safety import scalar
        from tools.walk_gen.safety.compose import Gap
        src = COUNT % ""
        # bti c; nop; str wzr, [x0]; ret
        text = ways(src, [0xD503245F, 0xD503201F, 0xB900001F, RET])
        self.assertIn("n := 0#32", heads(text)["way0"])
        # Default scalar.reduce (without bti=True) keeps old behavior: refuses bti, identical on plain code.
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "f.elf"
            elf.write_bytes(program({"f": (0xD503245F, RET), "g": (0x8B010000, RET)}))
            from tools.open_door import paths
            fn_bti = memory_ways._load_fns(elf, ["f"])["f"]
            prog_bti = paths.program(fn_bti.rows, [0])
            entry = scalar.Entry({0: "x0", 1: "x1"}, {0: "h0", 1: "h1"})
            with self.assertRaises(Gap):
                scalar.reduce(prog_bti, 0, prog_bti.paths[0].words, entry)
            fn_plain = memory_ways._load_fns(elf, ["g"])["g"]
            prog_plain = paths.program(fn_plain.rows, [0])
            w = prog_plain.paths[0].words[:prog_plain.paths[0].before_ret]
            a = scalar.reduce(prog_plain, 0, w, entry)
            b = scalar.reduce(prog_plain, 0, w, entry, bti=False)
            self.assertEqual((a.proof, a.values), (b.proof, b.values))


class SignedCallTests(unittest.TestCase):
    PACIASP, AUTIASP = 0xD503233F, 0xD50323BF
    ZERO_S = (PACIASP, 0xB900001F, 0xB900041F, AUTIASP, RET)
    RESET_S = (PACIASP, 0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xA8C17BFD, AUTIASP, RET)

    def make(self, source, words, callee_src=None, cuts=()):
        with tempfile.TemporaryDirectory() as d:
            elf, out = pathlib.Path(d) / "f.elf", pathlib.Path(d)
            elf.write_bytes(laid(words))
            if callee_src is not None:
                for name in words:
                    if name != "reset_count":
                        place = out / "OpenDoor" / name
                        place.mkdir(parents=True)
                        (place / "Memory.lean").write_text(memory.Writer(name, memory.read(callee_src), callee_src, memory.RULES).text(), encoding="utf-8")
            m = memory.read(source)
            fn = "reset_count" if "reset_count" in words else next(iter(words))
            return memory.Writer(fn, m, source, memory.RULES).text(memory_ways.maker(elf, fn, list(cuts), out, m.calls, signed=m.signed))

    def test_signed_leaf_calls_mistakes_and_scalar_default(self):
        from tools.walk_gen.safety import scalar
        from tools.walk_gen.safety.compose import Gap
        from tools.open_door import paths
        # Signed leaf
        leaf = self.make(COUNT % "" + " signed", {"zero_count": self.ZERO_S})
        self.assertIn("WorksSigned", leaf)
        self.assertIn("Pac.linkAt", leaf)
        # Signed -> signed, signed -> unsigned, unsigned -> signed
        s2s = self.make(COUNT % "" + " stack 16 calls zero_count signed",
                        {"zero_count": self.ZERO_S, "reset_count": self.RESET_S}, COUNT % "" + " signed")
        self.assertIn("CertiFFI.Card.Entry.CallSafety.MemorySignedCall.callSigned", s2s)
        self.assertIn("word_key 3", s2s)
        s2u = self.make(COUNT % "" + " stack 16 calls zero_count signed",
                        {"zero_count": CALL["zero_count"], "reset_count": self.RESET_S}, COUNT % "")
        self.assertIn("CertiFFI.Card.Entry.CallSafety.MemorySignedCall.callKeepKey", s2u)
        u2s = self.make(COUNT % "" + " stack 16 calls zero_count signed",
                        {"zero_count": self.ZERO_S, "reset_count": CALL["reset_count"]}, COUNT % "" + " signed")
        self.assertIn("CertiFFI.Card.Entry.CallSafety.SignedCall.stepOwnKeepKey", u2s)
        self.assertIn("Pac.keyOk_of_check", u2s)
        # Ordinary mistake 1: called function signs, description omits `signed`
        with self.assertRaises(SystemExit) as stop:
            self.make(COUNT % "" + " stack 16 calls zero_count",
                      {"zero_count": self.ZERO_S, "reset_count": CALL["reset_count"]}, COUNT % "" + " signed")
        self.assertIn("reaches zero_count, which signs its return address", str(stop.exception))
        # Ordinary mistake 2: caller restores x30 from wrong stack slot before autiasp (ldr x30, [sp, #0] instead of #8)
        wrong_lr = (self.PACIASP, 0xA9BF7BFD, 0x910003FD, ("bl", "zero_count"), 0xF94003FE, 0x910043FF, self.AUTIASP, RET)
        with self.assertRaises(Exception) as stop:
            self.make(COUNT % "" + " stack 16 calls zero_count signed",
                      {"zero_count": self.ZERO_S, "reset_count": wrong_lr}, COUNT % "" + " signed")
        self.assertIn("autiasp: x30 does not hold the signed return address", str(stop.exception))
        # Default scalar.reduce (signing=None) still refuses paciasp.
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "p.elf"
            elf.write_bytes(program({"f": self.ZERO_S}))
            fn = memory_ways._load_fns(elf, ["f"])["f"]
            prog = paths.program(fn.rows, [0])
            with self.assertRaises(Gap):
                scalar.reduce(prog, 0, prog.paths[0].words, scalar.Entry({0: "x0"}, {0: "h0"}))


    def test_signed_call_with_array(self):
        arr_callee = "memory (a : rwArray U32 @ x0 length n) (n : U64 @ x1) returns void signed"
        arr_caller = "memory (a : rwArray U32 @ x0 length n) (n : U64 @ x1) returns void stack 16 calls zero_count signed"
        words = {"zero_count": (self.PACIASP, 0xB4000041, 0xB900001F, self.AUTIASP, RET), "reset_count": self.RESET_S}
        out = self.make(arr_caller, words, arr_callee)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedRows", out)
        self.assertIn("CertiFFI.Card.Entry.CallSafety.MemorySignedCall.callSignedRows", out)


    def test_signed_tail_jump(self):
        jump_ok = (self.PACIASP, self.AUTIASP, 0x14000000 | (-7 & 0x3FFFFFF))
        out = self.make(COUNT % "" + " stack 0 calls zero_count signed",
                        {"zero_count": self.ZERO_S, "reset_count": jump_ok}, COUNT % "" + " signed")
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedJump", out)
        self.assertIn("CertiFFI.Card.Entry.CallSafety.MemorySignedCall.jumpSignedRows", out)
        # Missing autiasp before tail jump must be refused.
        jump_bad = (self.PACIASP, 0x14000000 | (-6 & 0x3FFFFFF))
        with self.assertRaises(Exception) as stop:
            self.make(COUNT % "" + " stack 0 calls zero_count signed",
                      {"zero_count": self.ZERO_S, "reset_count": jump_bad}, COUNT % "" + " signed")
        self.assertIn("x30 (still signed)", str(stop.exception))


    def test_signed_call_with_a_local_struct_at_any_address(self):
        from tools.open_door.test_shifted import bl, multi_program
        from tools.open_door.test_shifted import TEXT as at
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 32 calls helper signed anywhere"
        helper = RESTART + " signed anywhere"
        f = at + 0x20
        words = (0xD503233F, 0xA9BE7BFD, 0xF9000BFF, 0xF9000FE1, 0x910043E0, bl(f + 20, at), 0xA8C27BFD, 0xD50323BF, RET)
        with tempfile.TemporaryDirectory() as d:
            out = pathlib.Path(d)
            elf = out / "f.so"
            elf.write_bytes(multi_program([("helper", at, (0xD503233F, 0xF900001F, 0xD50323BF, RET), 0x12, 1), ("caller", f, words, 0x12, 1)]))
            (out / "OpenDoor" / "helper").mkdir(parents=True)
            (out / "OpenDoor" / "helper" / "Memory.lean").write_text(memory.Writer("helper", memory.read(helper), helper, memory.RULES).text(), encoding="utf-8")
            self.assertEqual(memory.uses_vectors(elf, "caller"), [])        # The call must not stop the search for vector registers.
            m = memory.read(src)
            text = memory.Writer("caller", m, src, memory.RULES).text(memory_ways.maker(elf, "caller", [], out, m.calls, signed=True, anywhere=True))
        memory.compared("caller", text)
        self.assertIn("[OpenDoor.helper.code base]", text)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedLocal", text)
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedAnywhere", text)

    def test_flags_stay_behind_cbz_and_tbz(self):
        # cmp x1, #0; cbz x1 or tbz x1, #0 (both to the last two instructions); b.lt there, too. gcc writes this for `if (b == 0) ... if (b < 0) ...`.
        # The branch in between reads a register and leaves the flags alone, so the condition is still the one of the cmp.
        for name, between, seen in (("cbz", 0xB4000081, "x1 ≠ 0#64"), ("tbz", 0x36000081, None)):
            with self.subTest(name):
                text = self.make(METER + "memory (c : rwStruct Meter @ x0) (b : I64 @ x1) returns void",
                                 {"f": (0xF100003F, between, 0x5400006B, 0xF900001F, RET, RET)})
                self.assertIn("x1.toInt < (0#64).toInt", text)
                if seen:
                    self.assertIn(seen, text)

    def test_call_at_any_address_without_signing(self):
        from tools.open_door.test_shifted import bl, multi_program
        from tools.open_door.test_shifted import TEXT as at
        f, zero = at + 0x20, 0xF900001F
        push, pop = 0xA9BF7BFD, 0xA8C17BFD                      # stp x29, x30, [sp, #-16]!; ldp x29, x30, [sp], #16
        frame = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack "
        numbers = "memory (a : U32 @ x0) returns U32 @ x0"
        row = "memory (d : roArray U64 @ x0 length 2) returns U64 @ x0"
        cases = {"struct": (frame + "16 calls helper anywhere", RESTART, (zero, RET), (push, bl(f + 4, at), pop, RET)),
                 "struct on the own stack": (frame + "32 calls helper anywhere", RESTART, (zero, RET),
                                             (0xA9BE7BFD, 0xF9000BFF, 0xF9000FE1, 0x910043E0, bl(f + 16, at), 0xA8C27BFD, RET)),
                 "numbers": (numbers + " stack 16 calls helper anywhere", numbers, (0x11001C00, RET), (push, bl(f + 4, at), pop, RET)),
                 # str x19, [sp, #16]; mov x19, x0; bl; mov x0, x19; bl; ldr x19, [sp, #16]
                 "two calls": (frame + "32 calls helper anywhere", RESTART, (zero, RET),
                               (0xA9BE7BFD, 0xF9000BF3, 0xAA0003F3, bl(f + 12, at), 0xAA1303E0, bl(f + 20, at), 0xF9400BF3, 0xA8C27BFD, RET)),
                 "array": (row + " stack 16 calls helper anywhere", row, (0xF9400000, RET), (push, bl(f + 4, at), pop, RET))}
        for name, (source, helper, callee, words) in cases.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as d:
                out, helper = pathlib.Path(d), helper + " anywhere"
                elf = out / "f.so"
                elf.write_bytes(multi_program([("helper", at, callee, 0x12, 1), ("caller", f, words, 0x12, 1)]))
                (out / "OpenDoor" / "helper").mkdir(parents=True)
                (out / "OpenDoor" / "helper" / "Memory.lean").write_text(memory.Writer("helper", memory.read(helper), helper, memory.RULES).text(), encoding="utf-8")
                m = memory.read(source)
                text = memory.Writer("caller", m, source, memory.RULES).text(memory_ways.maker(elf, "caller", [], out, m.calls, signed=False, anywhere=True))
                memory.compared("caller", text)
                # `code` and the called function's `code` need the load address everywhere.
                self.assertNotRegex(text, r"(?<!\()\bcode\.pc\b|helper\.code(?! base|\])")
                self.assertIn("(f := (OpenDoor.helper.code base))", text)
                self.assertIn("MemorySignedCall.returnsTo_shift", text)

    def test_signed_movable_anywhere(self):
        from tools.open_door import memory_example, test_shifted
        src = COUNT % "" + " signed anywhere"
        with tempfile.TemporaryDirectory() as d:
            elf = pathlib.Path(d) / "f.so"
            elf.write_bytes(test_shifted.program(self.ZERO_S))
            m = memory.read(src)
            w = memory.Writer("f", m, src, memory.RULES)
            out = w.text(memory_ways.maker(elf, "f", [], None, (), signed=m.signed, anywhere=m.anywhere))
            self.assertIn("Claim.Anywhere", out)
            self.assertIn("WorksSigned", out)
            self.assertIn("Pac.linkAt", out)
            ex = memory_example.write(w, memory_ways._load_fns(elf, ["f"])["f"], [], {})
            self.assertIn("Pac.On", ex)
            self.assertIn("code 0x10000000", ex)
            # Movable ELF without `anywhere` is refused.
            with self.assertRaises(SystemExit) as stop:
                memory_ways.maker(elf, "f", [], None, (), signed=True, anywhere=False)
            self.assertIn("add `anywhere`", str(stop.exception))
            # Fixed ELF with `anywhere` is refused.
            fixed = pathlib.Path(d) / "f.elf"
            fixed.write_bytes(program({"f": self.ZERO_S}))
            with self.assertRaises(SystemExit) as stop:
                memory_ways.maker(fixed, "f", [], None, (), signed=True, anywhere=True)
            self.assertIn("remove `anywhere`", str(stop.exception))



class SignedCombinationAndSafetyTests(unittest.TestCase):
    """Step 5 (untested combinations with `signed` refused) and Step 6 (corrupted/misrestored signed x30 refused)."""
    PACIASP, AUTIASP = 0xD503233F, 0xD50323BF
    ZERO_S = (PACIASP, 0xB900001F, 0xB900041F, AUTIASP, RET)

    def make_multi(self, source, words, callees, fn="caller", cuts=()):
        with tempfile.TemporaryDirectory() as d:
            elf, out = pathlib.Path(d) / "f.elf", pathlib.Path(d)
            elf.write_bytes(laid(words))
            for name, csrc in callees.items():
                place = out / "OpenDoor" / name
                place.mkdir(parents=True)
                (place / "Memory.lean").write_text(
                    memory.Writer(name, memory.read(csrc), csrc, memory.RULES).text(),
                    encoding="utf-8",
                )
            m = memory.read(source)
            return memory.Writer(fn, m, source, memory.RULES).text(
                memory_ways.maker(elf, fn, list(cuts), out, m.calls, signed=m.signed, anywhere=m.anywhere)
            )

    def assert_refused(self, source, words, callees, expected, fn="caller", cuts=()):
        with self.assertRaises((SystemExit, Exception)) as stop:
            self.make_multi(source, words, callees, fn=fn, cuts=cuts)
        self.assertIn(expected, str(stop.exception))

    # --- Step 5: combinations that neither side had ---

    def test_signed_local_struct(self):
        # Signed caller builds a 16-byte local Meter (two 64-bit fields) at [sp, #16] and calls helper.
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns void\n  stack 32 calls helper signed"
        words = {
            "helper": (0xF900001F, RET),
            "caller": (self.PACIASP, 0xA9BE7BFD, 0xF9000BFF, 0xF9000FE1, 0x910043E0, ("bl", "helper"), 0xA8C27BFD, self.AUTIASP, RET),
        }
        out = self.make_multi(src, words, {"helper": RESTART})
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedLocal", out)
        self.assertIn("MemorySignedCall.callKeepKeyLocal (i := 5)", out)
        memory.compared("caller", out)                  # `check` writes the file again and must find the same.
        with self.assertRaises(SystemExit):
            memory.compared("caller", out.replace("fun _ _ _ => 32", "fun _ _ _ => 48"))
        # The same with a helper that signs, too.
        words["helper"] = (self.PACIASP, 0xF900001F, self.AUTIASP, RET)
        self.assertIn("MemorySignedCall.callSignedLocal (i := 5)", self.make_multi(src, words, {"helper": RESTART + " signed"}))
        # One byte too low, the local would lie on the saved x30.
        words["caller"] = (*words["caller"][:4], 0x910023E0, *words["caller"][5:])
        self.assert_refused(src, words, {"helper": RESTART + " signed"}, "overlaps saved register")

    def test_signed_local_array(self):
        # Signed caller builds a 2-element U64 local array at [sp, #16] and calls sum2.
        ro_pair = "memory (a : roArray U64 @ x0 length 2) returns U64 @ x0"
        src = METER + "memory (c : rwStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0\n  stack 32 calls sum2 signed"
        words = {
            "sum2": (0xF9400000, RET),
            "caller": (self.PACIASP, 0xA9BE7BFD, 0xF9000BE1, 0xF9000FE1, 0x910043E0, ("bl", "sum2"), 0xA8C27BFD, self.AUTIASP, RET),
        }
        out = self.make_multi(src, words, {"sum2": ro_pair})
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemorySignedLocal", out)
        self.assertIn("MemorySignedCall.callKeepKeyLocalRows (i := 5)", out)
        memory.compared("caller", out)
        words["sum2"] = (self.PACIASP, 0xF9400000, self.AUTIASP, RET)
        self.assertIn("MemorySignedCall.callSignedLocalRows (i := 5)", self.make_multi(src, words, {"sum2": ro_pair + " signed"}))
        # The element that nobody wrote may not be handed on.
        words["caller"] = (*words["caller"][:3], 0xD503201F, *words["caller"][4:])
        self.assert_refused(src, words, {"sum2": ro_pair + " signed"}, "is not written")

    def test_signed_refuses_out_struct_and_out_array(self):
        with self.assertRaises(SystemExit) as stop:
            memory.read(OUT_METER + " signed")
        self.assertIn("outStruct together with `signed`", str(stop.exception))
        with self.assertRaises(SystemExit) as stop:
            memory.read(OUT_SPLIT + " signed")
        self.assertIn("outArray together with `signed`", str(stop.exception))

    def test_signed_refuses_calling_out_struct_and_out_array(self):
        src_s = METER + "memory (c : rwStruct Meter @ x0) (limit : U64 @ x1) returns void\n  stack 16 calls start signed"
        words_s = {
            "start": (0xF900001F, 0xF9000401, RET),
            "caller": (self.PACIASP, 0xA9BF7BFD, ("bl", "start"), 0xA8C17BFD, self.AUTIASP, RET),
        }
        self.assert_refused(src_s, words_s, {"start": OUT_METER}, "has outStruct or outArray")

        src_a = "memory (a : rwArray U64 @ x0 length 2) (x : U64 @ x1) returns void\n  stack 16 calls split signed"
        words_a = {
            "split": (0xF9000001, 0xF9000401, RET),
            "caller": (self.PACIASP, 0xA9BF7BFD, ("bl", "split"), 0xA8C17BFD, self.AUTIASP, RET),
        }
        self.assert_refused(src_a, words_a, {"split": OUT_SPLIT}, "has outStruct or outArray")

    def test_signed_refuses_sub64_own_stack_values(self):
        # Own stack stores/loads of 32, 16, and 8 bits in a signed function must each be refused.
        cases = [
            (32, 0xB90013E1, 0xB94013E1, "a 32-bit value on the own stack in a `signed` function"),
            (16, 0x790023E1, 0x794023E1, "a 16-bit value on the own stack in a `signed` function"),
            (8,  0x390043E1, 0x394043E1, "an 8-bit value on the own stack in a `signed` function"),
        ]
        src = ("struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
               "memory (c : rwStruct Count @ x0) (v : U64 @ x1) returns void stack 32 calls zero_count signed")
        for bits, st, ld, expected in cases:
            with self.subTest(bits=bits):
                words = {
                    "zero_count": self.ZERO_S,
                    "caller": (self.PACIASP, 0xA9BE7BFD, st, ("bl", "zero_count"), ld, 0xA8C27BFD, self.AUTIASP, RET),
                }
                self.assert_refused(src, words, {"zero_count": COUNT % "" + " signed"}, expected)

    def test_signed_refuses_c_int_length(self):
        # Direct signed functions with C int / non-64-bit / scaled array lengths.
        for bad in (
            "memory (a : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0 signed",
            "memory (a : roArray U64 @ x0 length n) (n : U32 @ x1) returns U64 @ x0 signed",
            "memory (a : roArray U64 @ x0 length 2 * n) (n : I32 @ x1) returns U64 @ x0 signed",
            "struct Slice size 16 align 8 [data : U64 @ 0, len : I32 @ 8]\n"
            "memory (sl : roStruct Slice @ x0) (a : roArray U64 @ sl.data length sl.len) returns U64 @ x0 signed",
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(SystemExit) as stop:
                    memory.read(bad)
                self.assertIn("C int or scaled array length together with `signed`", str(stop.exception))
        # Signed caller calling an unsigned callee with a C int length.
        callee = "memory (a : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        caller = "memory (a : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0 stack 16 calls sum_i32 signed"
        words = {
            "sum_i32": (0xF9400000, RET),
            "caller": (self.PACIASP, 0xA9BF7BFD, ("bl", "sum_i32"), 0xA8C17BFD, self.AUTIASP, RET),
        }
        self.assert_refused(caller, words, {"sum_i32": callee}, "C int or scaled array length")

    def test_signed_refuses_a_callee_that_calls_or_reads_a_table(self):
        """The rules for signed calls know one called function without tables. So the two newer forms of a called function stop here."""
        C, signed = ConstantCallTests, (self.PACIASP, 0xA9BF7BFD, ("bl", "g"), 0xA8C17BFD, self.AUTIASP, RET)
        table = C.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0 constants price : U16 length 4"
        plain = C.STRUCT + "memory (box : roStruct Meter @ x0) returns U32 @ x0"
        level = plain + " stack 16 calls h"
        for functions, specs, calls, said in (
                ({"g": C.H_ONE}, [("g", table)], ["g"], "calls g: it reads a table (`constants`)"),
                ({"h": (0xB9400000, RET), "g": C.call_stub("h")}, [("h", plain), ("g", level)], ["g", "h"], "calls g: it calls other functions itself")):
            with self.subTest(said=said), tempfile.TemporaryDirectory() as d:
                elf, out = pathlib.Path(d) / "p.elf", pathlib.Path(d)
                elf.write_bytes(C.build_elf({**functions, "f": signed}, [("price", C.PRICE)])[0])
                for name, source in specs:
                    m = memory.read(source)
                    w = memory.Writer(name, m, source, memory.RULES)
                    w.bytes = memory.from_file(elf, name, m.constants, m.calls)
                    (out / "OpenDoor" / name).mkdir(parents=True)
                    (out / "OpenDoor" / name / "Memory.lean").write_text(w.text(memory_ways.maker(elf, name, [], out, m.calls)), encoding="utf-8")
                with self.assertRaises(SystemExit) as stop:
                    memory_ways.maker(elf, "f", [], out, calls, signed=True)
                self.assertIn(said, str(stop.exception))
                self.assertIn("not supported yet behind a function with `signed`", str(stop.exception))

    def test_signed_refuses_nullable_struct(self):
        with self.assertRaises(SystemExit) as stop:
            memory.read("struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
                        "memory (c : rwStruct Count @ x0 or null) returns void signed")
        self.assertIn("may be NULL (`or null`) together with `signed`", str(stop.exception))
        callee = ("struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
                  "memory (c : rwStruct Count @ x0 or null) returns void")
        caller = COUNT % "" + " stack 16 calls maybe_zero signed"
        words = {
            "maybe_zero": (0xB4000040, 0xB900001F, RET),
            "caller": (self.PACIASP, 0xA9BF7BFD, ("bl", "maybe_zero"), 0xA8C17BFD, self.AUTIASP, RET),
        }
        self.assert_refused(caller, words, {"maybe_zero": callee}, "may be NULL (`or null`)")

    # --- Step 6: store touching signed x30 slot, or x30 restored from another place ---

    def test_signed_refuses_store_touching_signed_lr_slot(self):
        src = ("struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
               "memory (c : rwStruct Count @ x0) (v : U64 @ x1) returns void stack 16 calls zero_count signed")
        callee = {"zero_count": COUNT % "" + " signed"}
        # 1. Direct 64-bit overwrite of [sp, #8] where signed x30 was saved.
        direct_overwrite = (self.PACIASP, 0xA9BF7BFD, 0xF90007E0, ("bl", "zero_count"), 0xA8C17BFD, self.AUTIASP, RET)
        self.assert_refused(src, {"zero_count": self.ZERO_S, "caller": direct_overwrite}, callee,
                            "autiasp: x30 does not hold the signed return address")
        # 2. Pair store stp x0, x1, [sp, #0] overlapping [sp, #8].
        pair_overwrite = (self.PACIASP, 0xA9BF7BFD, ("bl", "zero_count"), 0xA90007E0, 0xA8C17BFD, self.AUTIASP, RET)
        self.assert_refused(src, {"zero_count": self.ZERO_S, "caller": pair_overwrite}, callee,
                            "autiasp: x30 does not hold the signed return address")
        # 3. Indexed store str x0, [sp, x1] that may touch [sp, #8].
        indexed_store = (self.PACIASP, 0xA9BF7BFD, 0xF8216BE0, ("bl", "zero_count"), 0xA8C17BFD, self.AUTIASP, RET)
        self.assert_refused(src, {"zero_count": self.ZERO_S, "caller": indexed_store}, callee,
                            "an index register on the own stack is not supported yet")
        # 4. Store through a copy of sp (mov x29, sp; str x0, [x29, #8]).
        via_fp = (self.PACIASP, 0xA9BF7BFD, 0x910003FD, 0xF90007A0, ("bl", "zero_count"), 0xA8C17BFD, self.AUTIASP, RET)
        self.assert_refused(src, {"zero_count": self.ZERO_S, "caller": via_fp}, callee,
                            "a load or store through a copy of the stack pointer (x29) is not supported yet")
        # 5. Conditional overwrite on one branch only (cbz x1, +8; str x0, [sp, #8]; bl ...).
        branch_overwrite = (self.PACIASP, 0xA9BF7BFD, 0xB4000041, 0xF90007E0, ("bl", "zero_count"), 0xA8C17BFD, self.AUTIASP, RET)
        self.assert_refused(src, {"zero_count": self.ZERO_S, "caller": branch_overwrite}, callee,
                            "a load from the own stack of something that the function did not save there")

    def test_signed_refuses_lr_restored_from_another_place(self):
        src16 = COUNT % "" + " stack 16 calls zero_count signed"
        src32 = ("struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
                 "memory (c : rwStruct Count @ x0) (v : U64 @ x1) returns void stack 32 calls zero_count signed")
        callee = {"zero_count": COUNT % "" + " signed"}
        # 1. Swapped pair restore: ldp x30, x29, [sp], #16 puts saved x29 into x30.
        swapped = (self.PACIASP, 0xA9BF7BFD, ("bl", "zero_count"), 0xA8C177FE, self.AUTIASP, RET)
        self.assert_refused(src16, {"zero_count": self.ZERO_S, "caller": swapped}, callee,
                            "autiasp: x30 does not hold the signed return address")
        # 2. Restoring x30 from an own-value stack slot [sp, #16] instead of [sp, #8].
        from_own = (self.PACIASP, 0xA9BE7BFD, 0xF9000BE1, ("bl", "zero_count"), 0xF9400BFE, 0x910083FF, self.AUTIASP, RET)
        self.assert_refused(src32, {"zero_count": self.ZERO_S, "caller": from_own}, callee,
                            "autiasp: x30 does not hold the signed return address")
        # 3. Restoring x30 from [sp, #0] without autiasp before ret.
        no_autiasp = (self.PACIASP, 0xA9BF7BFD, ("bl", "zero_count"), 0xF94003FE, 0x910043FF, RET)
        self.assert_refused(src16, {"zero_count": self.ZERO_S, "caller": no_autiasp}, callee,
                            "at the return x30 is not what it was at the call")


class OutFillReadBackTests(unittest.TestCase):
    """Reading back values written into an outStruct or fixed-length outArray."""
    TWO = "struct Two size 8 align 4 [a : U32 @ 0, b : U32 @ 4]\n"
    OUT_TWO = TWO + "memory (q : outStruct Two @ x0) (v : U32 @ x1) returns U32 @ x0"
    OUT_TWO_TWO = TWO + "memory (q : outStruct Two @ x0) (v : U32 @ x1) (w : U32 @ x2) returns U32 @ x0"
    OUT_METER_RET = METER + "memory (c : outStruct Meter @ x0) (v : U64 @ x1) returns U64 @ x0"
    THREE = "struct Three size 16 align 8 [a : U32 @ 0, b : U32 @ 4, c : U64 @ 8]\n"
    OUT_THREE = THREE + "memory (q : outStruct Three @ x0) (v : U64 @ x1) returns U64 @ x0"
    OUT_ARR_RET = "memory (a : outArray U64 @ x0 length 2) (v : U64 @ x1) returns U64 @ x0"
    OUT_ARR32 = "memory (a : outArray U32 @ x0 length 2) (v : U32 @ x1) returns U32 @ x0"
    OUT_ARR32_TWO = "memory (a : outArray U32 @ x0 length 2) (v : U32 @ x1) (w : U32 @ x2) returns U32 @ x0"
    START_W = (0xF900001F, 0xF9000401, RET)      # str xzr, [x0]; str x1, [x0, #8]; ret
    SPLIT_W = (0xF9000001, 0xF9000401, RET)      # str x1, [x0]; str x1, [x0, #8]; ret

    def refused_leaf(self, source, words, *parts, cuts=()):
        with self.assertRaises(memory_ways.Gap) as stop:
            ways(source, words, cuts=cuts)
        for p in parts:
            self.assertIn(p, str(stop.exception))

    def test_written_field_read_64_and_32(self):
        # 64-bit: str xzr, [x0]; str x1, [x0, #8]; ldr x0, [x0, #8]; ret
        out64 = ways(self.OUT_METER_RET, (0xF900001F, 0xF9000401, 0xF9400400, RET))
        self.assertIn("theorem load_c_limit", out64)
        self.assertIn("now.loadFill", out64)
        self.assertNotIn("theorem load_c_used", out64)
        self.assertIn("(x1, { m with c := { used := 0#64, limit := x1 } })", out64)
        # 32-bit: add w2, w1, #1; stp w1, w2, [x0]; ldr w0, [x0, #4]; ret
        out32 = ways(self.OUT_TWO, (0x11000422, 0x29000801, 0xB9400400, RET))
        self.assertIn("theorem load_q_b", out32)
        self.assertIn("now.loadFill", out32)
        self.assertNotIn("theorem load_q_a", out32)

    def test_written_field_read_with_its_sign(self):
        # stp w1, w1, [x0]; ldrsw x0, [x0, #4]; ret
        src = self.TWO + "memory (q : outStruct Two @ x0) (v : U32 @ x1) returns U64 @ x0"
        out = ways(src, (0x29000401, 0xB9800400, RET))
        self.assertIn("now.loadFill", out)
        self.assertIn("BitVec.signExtend 64", out)
        # The same from an array: stp w1, w1, [x0]; ldrsw x0, [x0, #4]; ret
        arr = "memory (a : outArray U32 @ x0 length 2) (v : U32 @ x1) returns U64 @ x0"
        self.assertIn("BitVec.signExtend 64", ways(arr, (0x29000401, 0xB9800400, RET)))
        self.refused_leaf(arr, (0xB9000001, 0xB9800402, 0xB9000401, RET), "a[1]", "not written on every way before this load")

    def test_ldp_of_two_written_fields_64_and_32(self):
        # 64-bit ldp: add x2, x1, #1; stp x1, x2, [x0]; ldp x1, x0, [x0]; add x0, x1, x0; ret
        out64 = ways(self.OUT_METER_RET, (0x91000422, 0xA9000801, 0xA9400001, 0x8B000020, RET))
        self.assertIn("theorem load_c_used_limit", out64)
        self.assertIn("now.loadFillPairX", out64)
        self.assertNotIn("theorem load_c_used ", out64)
        # 32-bit ldp: stp w1, w2, [x0]; ldp w1, w0, [x0]; add w0, w1, w0; ret
        out32 = ways(self.OUT_TWO_TWO, (0x29000801, 0x29400001, 0x0B000020, RET))
        self.assertIn("theorem load_q_a_b", out32)
        self.assertIn("now.loadFillPairW", out32)

    def test_written_array_element_and_ldp(self):
        # Single 64-bit element: str x1, [x0]; ldr x1, [x0]; add x1, x1, #1; str x1, [x0, #8]; ret
        out64 = ways(OUT_SPLIT, (0xF9000001, 0xF9400001, 0x91000421, 0xF9000401, RET))
        self.assertIn("theorem load_a ", out64)
        self.assertIn("now.loadFillArray", out64)
        self.assertNotIn("theorem load_a_two", out64)
        # Single 32-bit element: str w1, [x0]; ldr w2, [x0]; str w2, [x0, #4]; mov w0, w2; ret
        out32 = ways(self.OUT_ARR32, (0xB9000001, 0xB9400002, 0xB9000402, 0x2A0203E0, RET))
        self.assertIn("theorem load_a ", out32)
        self.assertIn("now.loadFillArray", out32)
        # 64-bit ldp of two array elements: stp x1, x1, [x0]; ldp x1, x0, [x0]; add x0, x1, x0; ret
        out_ldp64 = ways(self.OUT_ARR_RET, (0xA9000401, 0xA9400001, 0x8B000020, RET))
        self.assertIn("theorem load_a_two", out_ldp64)
        self.assertIn("now.loadFillArrayPairX", out_ldp64)
        # 32-bit ldp of two array elements: stp w1, w2, [x0]; ldp w1, w0, [x0]; add w0, w1, w0; ret
        out_ldp32 = ways(self.OUT_ARR32_TWO, (0x29000801, 0x29400001, 0x0B000020, RET))
        self.assertIn("theorem load_a_two", out_ldp32)
        self.assertIn("now.loadFillArrayPairW", out_ldp32)

    def test_read_after_call_struct_and_array(self):
        # Caller passes outStruct to outStruct callee `start`, then loads c.limit.
        src_s = METER + "memory (c : outStruct Meter @ x0) (limit : U64 @ x1) returns U64 @ x0\n  stack 32 calls start"
        words_s = {
            "start": self.START_W,
            "caller": (0xA9BE7BFD, 0xF9000BF3, 0xAA0003F3, ("bl", "start"),
                       0xF9400660, 0xF9400BF3, 0xA8C27BFD, RET),
        }
        out_s = multi_caller(src_s, words_s, {"start": OUT_METER})
        self.assertIn("theorem load_c_limit", out_s)
        self.assertIn("f_c_limit", out_s)
        # Caller passes outArray to outArray callee `split`, then ldp loads both elements.
        src_a = "memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns U64 @ x0\n  stack 32 calls split"
        words_a = {
            "split": self.SPLIT_W,
            "caller": (0xA9BE7BFD, 0xF9000BF3, 0xAA0003F3, ("bl", "split"),
                       0xA9400261, 0xF9400BF3, 0xA8C27BFD, 0x8B000020, RET),
        }
        out_a = multi_caller(src_a, words_a, {"split": OUT_SPLIT})
        self.assertIn("theorem load_a_two", out_a)
        self.assertIn("f_a_0 + f_a_1", out_a)

    def test_written_on_both_ways_meeting_at_cut(self):
        # Both branches write c.used and c.limit, meet at cut 5, then load c.limit.
        # 0: str xzr, [x0]  1: cbz x1, +3 (->4)  2: str x1, [x0, #8]  3: b +2 (->5)
        # 4: str xzr, [x0, #8]  5: ldr x0, [x0, #8]  6: ret
        words = (0xF900001F, 0xB4000061, 0xF9000401, 0x14000002, 0xF900041F, 0xF9400400, RET)
        out = ways(self.OUT_METER_RET, words, cuts=(5,))
        self.assertIn("theorem load_c_limit", out)
        self.assertIn("From5", out)

    def test_refused_before_write_one_way_and_other_element(self):
        # Before any write (struct and array).
        self.refused_leaf(self.OUT_METER_RET, (0xAA0003E2, 0xF9400400, 0xA9000441, RET),
                          "c.limit", "not written on every way before this load")
        self.refused_leaf(self.OUT_ARR_RET, (0xAA0003E2, 0xF9400000, 0xA9000441, RET),
                          "a[0]", "not written on every way before this load")
        # Written on one of two ways only (without cut and with join cut).
        # 0: mov x2, x0  1: cbz x1, +2 (->3)  2: str x1, [x2, #8]  3: ldr x0, [x2, #8]  4: str xzr, [x2]  5: ret
        one_way = (0xAA0003E2, 0xB4000041, 0xF9000441, 0xF9400440, 0xF900005F, RET)
        self.refused_leaf(self.OUT_METER_RET, one_way, "c.limit", "not written on every way before this load")
        self.refused_leaf(self.OUT_METER_RET, one_way, "c.limit", "not written on every way before this load", cuts=(3,))
        # Written on one of two ways only for outArray.
        one_way_a = (0xAA0003E2, 0xF9000041, 0xB4000041, 0xF9000441, 0xF9400440, 0xF900045F, RET)
        self.refused_leaf(self.OUT_ARR_RET, one_way_a, "a[1]", "not written on every way before this load")
        self.refused_leaf(self.OUT_ARR_RET, one_way_a, "a[1]", "not written on every way before this load", cuts=(4,))
        # Another element (wrote a[0], reads a[1]) and another field (wrote c.used, reads c.limit).
        self.refused_leaf(self.OUT_ARR_RET, (0xAA0003E2, 0xF9000001, 0xF9400400, 0xF900045F, RET),
                          "a[1]", "not written on every way before this load")
        self.refused_leaf(self.OUT_METER_RET, (0xF900001F, 0xF9400402, 0xF9000401, RET),
                          "c.limit", "not written on every way before this load")
        # ldp where only the first field / element was written.
        self.refused_leaf(self.OUT_METER_RET, (0xF900001F, 0xA9400001, 0xF9000401, RET),
                          "c.limit", "not written on every way before this load")
        self.refused_leaf(self.OUT_ARR_RET, (0xF9000001, 0xA9400001, 0xF9000401, RET),
                          "a[1]", "not written on every way before this load")

    def test_refused_partial_field_one_and_half_and_padding(self):
        # Half of a written 64-bit field (low 32 bits: ldr w2, [x0]; high 32 bits: ldr w2, [x0, #4]).
        self.refused_leaf(self.OUT_METER_RET, (0xF9000001, 0xB9400002, 0xF9000401, RET),
                          "bytes 0 to 3 of c are not one field of the struct line")
        self.refused_leaf(self.OUT_METER_RET, (0xF9000001, 0xB9400402, 0xF9000401, RET),
                          "bytes 4 to 7 of c are not one field of the struct line")
        # One and a half fields: Three has a:U32@0, b:U32@4, c:U64@8; ldr x2, [x0, #4] covers b + half of c (bytes 4..11).
        # (Use ldur x2, [x0, #4] = 0xF8404002; and also ldr x2, [x0] covering a + b on Three, and Padded a + padding.)
        self.refused_leaf(self.OUT_THREE, (0xB9000001, 0xB9000401, 0xF9000401, 0xF8404002, RET),
                          "bytes 4 to 11 of q are not one field of the struct line")
        self.refused_leaf(self.OUT_THREE, (0xB9000001, 0xB9000401, 0xF9000401, 0xF9400002, RET),
                          "bytes 0 to 7 of q are not one field of the struct line")
        # Padding bytes (Padded has a:U32@0, b:U64@8; bytes 4..7 are padding).
        self.refused_leaf(OUT_PADDED, (0xB9000001, 0xF9000401, 0xB9400402, RET),
                          "bytes 4 to 7 of q are not one field of the struct line")
        # Half of a written 64-bit array element (ldr w2, [x0] on outArray U64).
        self.refused_leaf(self.OUT_ARR_RET, (0xF9000001, 0xB9400002, 0xF9000401, RET),
                          "4 bytes at a time from a, whose elements have 8")

    def test_refused_loop_filled_out_array(self):
        # Dynamic-length outArray filled by a loop: loading inside the loop stays refused with a clear sentence.
        # 0: mov x3, #0  1: nop  2: ldr x4, [x0, x3, lsl #3]  3: str x2, [x0, x3, lsl #3]
        # 4: add x3, x3, #1  5: cmp x3, x1  6: b.ne -4  7: ret
        loop_dyn = (0xD2800003, 0xD503201F, 0xF8637804, 0xF8237802, 0x91000463, 0xEB01007F, 0x54FFFF81, RET)
        self.refused_leaf(OUT_SPREAD, loop_dyn, "cannot load from a: a is an outArray", "length is not fixed", cuts=(2,))
        # Dynamic-length outArray even without a loop: writing a[0] then loading a[0] stays refused.
        self.refused_leaf(OUT_SPREAD, (0xF9000002, 0xF9400003, RET),
                          "cannot load from a: a is an outArray", "length is not fixed")
        # Fixed-length outArray filled by a loop: loading stays refused with a clear sentence.
        loop_fix = (0xD2800002, 0xD503201F, 0xF8627803, 0xF8227801, 0x91000442, 0xF100205F, 0x54FFFF81, RET)
        self.refused_leaf(OUT_LEVEL8, loop_fix, "cannot load from a: a is an outArray", "filled by a loop", cuts=(2,))

class CallThatNeverHappens(unittest.TestCase):
    """`--never`: the ways to such a call are left out, as in `paths`. The statement stays the same."""
    SOURCE = ("struct Item size 8 align 4 [ok : U32 @ 0, value : U32 @ 4]\n"
              "memory (t : roStruct Item @ x0) returns U32 @ x0 requires m.t.ok ≠ 0#32")
    # ldr w1,[x0]; cbz w1,4; ldr w0,[x0,#4]; ret; bl panic
    WORDS = {"f": [0xb9400001, 0x34000061, 0xb9400400, RET, 0x94000001], "panic": [RET]}

    def text(self, never=(), functions=None):
        with tempfile.TemporaryDirectory() as folder:
            elf = pathlib.Path(folder) / "f.elf"
            elf.write_bytes(program(functions or self.WORDS))
            return memory.Writer("f", memory.read(self.SOURCE), self.SOURCE, "R").text(memory_ways.maker(elf, "f", [], never=never))

    def test_the_other_ways_are_written(self):
        text = self.text(["panic"])
        self.assertIn("result : r = m.t.value", text)
        alone = memory.Writer("f", memory.read(self.SOURCE), self.SOURCE, "R").text()
        claim = "/-! ## 3. "
        self.assertEqual(text.split(claim)[0].split("## 1. ")[1], alone.split(claim)[0].split("## 1. ")[1])

    def test_without_the_word_it_is_refused(self):
        with self.assertRaises(SystemExit):
            self.text()

    def test_a_function_that_is_not_called(self):
        with self.assertRaisesRegex(SystemExit, "no call of it in f"):
            self.text(["abort"])

    def test_another_call_must_be_named_too(self):
        # ldr w1,[x0]; cbz w1,4; ldr w0,[x0,#4]; bl other; bl panic
        words = {"f": [0xb9400001, 0x34000061, 0xb9400400, 0x94000003, 0x94000001], "panic": [RET], "other": [RET]}
        with self.assertRaisesRegex(SystemExit, "f calls other, too: .* or give --never other"):
            self.text(["panic"], words)

    def test_a_file_that_is_loaded_at_any_address(self):
        # The command itself: it looks at the addresses in the code before it writes ways, and that refusal advises --never.
        from tools.open_door import test_shifted
        with tempfile.TemporaryDirectory() as folder:
            elf, source = pathlib.Path(folder) / "f.so", pathlib.Path(folder) / "mem.txt"
            elf.write_bytes(test_shifted.program([0x10000000, RET]))         # adr x0, .
            source.write_text(self.SOURCE.replace("returns U32 @ x0", "returns U32 @ x0 anywhere"), encoding="utf-8")
            def said(*more):
                argv = ["memory", "--function", "f", "--memory", str(source), "--out", folder, "--elf", str(elf), *more]
                with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as stop:
                    memory.main()
                return str(stop.exception)
            first = said("--never", "panic")
            advice = "an option must name it. If only calls that your claim leaves out need it, name what they call with --never"
            with mock.patch("tools.open_door.listing.describe", side_effect=ValueError(advice)):
                second = said()
        self.assertTrue(first.startswith("ERROR: --never together with a file that is loaded at any address is not supported yet. Leave out --elf"), first)
        self.assertIn(advice + ". But this command does not take --never for such a file yet. Leave out --elf", second)


class LongValueTests(unittest.TestCase):
    SRC = "memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) (x : U64 @ x2) returns U64 @ x0"

    def test_long_value_used_twice(self):
        # ldr x3,[x0]; add x2,x2,x3; eor x2,x2,x2,lsr#3; add x2,x2,#17; add x0,x2,x2,lsl#2; ret
        # v3 has length 63 (>= LONG = 60) and is used twice in x0 := v3 + (v3 <<< 2).
        t = ways(self.SRC, [0xF9400003, 0x8B030042, 0xCA420C42, 0x91004442, 0x8B020840, RET])
        head = heads(t)["way0"]
        self.assertIn("let v3 : BitVec 64 := ((x2 + (m.d[0])) ^^^ ((x2 + (m.d[0])) >>> (3 : Nat))) + 17#64", head)
        self.assertIn("r = (v3 + (v3 <<< (2 : Nat)), m)", head)
        body = t[t.index("theorem way0"):t.index("\ntheorem prove")]
        self.assertIn("let v3 : BitVec 64 := v2 + 17#64", body)
        self.assertIn("have result : r = (v4, m) := result", body)
        # Chain of 8 doubling rounds (as in mix30): base hits LONGEST, naming keeps every expression short.
        chain = [0xF9400003, 0x8B030042]
        for _ in range(4):
            chain += [0xCA420C42, 0x91004442, 0x8B020842]  # eor lsr#3; add #17; add lsl#2
        chain += [0xAA0203E0, RET]  # mov x0, x2; ret
        t_chain = ways(self.SRC, chain)
        head_chain = heads(t_chain)["way0"]
        self.assertIn("let v3 : BitVec 64 :=", head_chain)
        self.assertIn("let v6 : BitVec 64 :=", head_chain)
        self.assertIn("let v9 : BitVec 64 :=", head_chain)
        self.assertIn("let v12 : BitVec 64 :=", head_chain)

    def test_short_value_used_twice(self):
        # ldr x3,[x0]; add x2,x2,x3; eor x0,x2,x2,lsr#3; ret
        # v1 = x2 + (m.d[0]) has length 14 (< LONG = 60) and is used twice: stays written out.
        t = ways(self.SRC, [0xF9400003, 0x8B030042, 0xCA420C40, RET])
        head = heads(t)["way0"]
        self.assertNotIn("let v", head)
        self.assertIn("r = ((x2 + (m.d[0])) ^^^ ((x2 + (m.d[0])) >>> (3 : Nat)), m)", head)
        body = t[t.index("theorem way0"):t.index("\ntheorem prove")]
        self.assertNotIn("let load0 :=", body)

    def test_no_long_value(self):
        # A simple way with no long value has no `let v` in the statement.
        # ldr x3,[x0]; add x0,x2,x3; ret
        t = ways(self.SRC, [0xF9400003, 0x8B030040, RET])
        head = heads(t)["way0"]
        self.assertNotIn("let v", head)
        self.assertIn("r = (x2 + (m.d[0]), m)", head)
        body = t[t.index("theorem way0"):t.index("\ntheorem prove")]
        self.assertNotIn("let load0 :=", body)
        self.assertNotIn("have result :", body)
        # LONGEST still refuses a single-use chain longer than LONGEST characters.
        # 500x (add x2, x2, #1): each step is used once, so nothing is named, and text exceeds LONGEST (4000).
        too_long = [0x91000442] * 500 + [0xAA0203E0, RET]
        with self.assertRaises(Exception) as stop:
            ways(self.SRC, too_long)
        self.assertIn("too long to write out", str(stop.exception))

if __name__ == "__main__":
    unittest.main()
