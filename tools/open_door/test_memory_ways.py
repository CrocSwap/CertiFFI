# SPDX-License-Identifier: Apache-2.0
"""What the author of a proof sees of the ways through a function, and what is refused. Without Lean: whether Lean accepts the proofs in the
text is not shown here."""
import pathlib
import re
import tempfile
import unittest

from tools.open_door import memory, memory_ways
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


    def test_a_load_that_moves_its_pointer_writes_the_value_first(self):
        # ldr x1, [x0], #8; mov x0, x1; ret. Paths.lean writes x1, then x0.
        source = "memory (a : roArray U64 @ x0 length n) (n : U64 @ x1) returns U64 @ x0"
        text = ways(source, [0xF8408401, 0xAA0103E0, RET])
        self.assertIn("congr_two (fun x y => (t.g.setIfInBounds 1 x).setIfInBounds 0 y) (Transfer.loadX _)", text)
        self.assertIn("((t.g.setIfInBounds 1 (m.a[0])).setIfInBounds 0 (itemAt s aArray 1))", text)
        self.refused(source, [0xF85F8401, 0xAA0103E0, RET], "moves by -8 bytes")
        self.refused(source, [0xF8404401, 0xAA0103E0, RET], "moves by 4 bytes")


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
        self.refused([*self.SUB[:3], 0xB9000BE1, *self.SUB[4:]], "a part of a register on the function's own stack")                              # str w1, [sp, #8]
        self.refused([*self.SUB[:7], 0x910043FF, RET], "at the return the stack pointer is not what it was at the call")                          # add sp, sp, #16
        # A value of its own in the place of x30: the return address is gone.
        self.refused([*self.SUB[:3], 0xF9000FE1, *self.SUB[4:5], 0xF9400FE0, *self.SUB[6:]], "at the return x30 is not what it was at the call")  # str x1, [sp, #24]


if __name__ == "__main__":
    unittest.main()
