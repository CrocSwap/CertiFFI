# SPDX-License-Identifier: Apache-2.0
"""tools.open_door.memory: what it writes, and what it refuses."""
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest

from . import check, memory
from .test_check import RET, laid

LOG = "struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24]\n"
COUNT = "struct Count size 8 align 4 [n : U32 @ 0, last : U32 @ 4]\n"
PUT = ("memory (l : rwStruct Log @ x0) (c : rwStruct Count @ l.full or null) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1)\n"
       "  returns U32 @ x0 position l.next in d")


def text(source):
    return memory.Writer("f", memory.read(source), source, "R").text()


class MemoryTests(unittest.TestCase):
    def test_a_taken_name_says_by_what(self):
        for n, why in (("m", "uses it itself, as it does s, m0, E, V, p, i, k,"), ("k", "uses it itself, as it does s, m, m0,"), ("end", "a word of its own")):
            self.refused(f"memory ({n} : U64 @ x0) returns U64 @ x0", f"the name {n} is taken: ", why)
        self.refused("memory (a : U64 @ x0) (a : U64 @ x1) returns U64 @ x0", "the name a is taken: another argument has it already")
        table = "memory (a : U64 @ x0) returns U64 @ x0 constants {} : U16 length 4"
        for n, why in (("a", "an argument has it already"), ("p", "uses it itself"), ("model", "defines it itself")):
            self.refused(table.format(n), f"the name {n} is taken: ", why)

    def test_two_called_functions_need_a_comma(self):
        head = "struct S size 8 align 8 [v : U64 @ 0]\nmemory (a : rwStruct S @ x0) returns void stack 16 "
        for word in ("calls", "assumes"):
            self.refused(head + word + " f g", f"{word} other, second")
            m = memory.read(head + word + " other, second")     # What the message shows is accepted.
            self.assertEqual([*m.calls, *m.assumes], ["other", "second"])

    def refused(self, source, *words):
        with self.assertRaises(SystemExit) as stop:
            text(source)
        for w in words:
            self.assertIn(w, str(stop.exception))

    def test_blocks_are_what_the_line_says(self):
        out = text(LOG + COUNT + PUT)
        self.assertIn("abbrev lBlock : Block := ⟨.reg 0, 32, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩, ⟨16, 8, 1, []⟩, ⟨24, 4, 1, []⟩], .update, false, false⟩", out)
        self.assertIn("abbrev cBlock : Block := ⟨.stored (.reg 0) 0, 8, 4, [⟨0, 4, 1, []⟩, ⟨4, 4, 1, []⟩], .update, true, false⟩", out)
        self.assertIn("abbrev dArray : ArrayArg := ⟨8, .stored (.reg 0) 8, .stored (.reg 0) 24 4, .update⟩", out)
        self.assertIn("  next : Nat", out)
        self.assertIn("(view s x ys).l.next ≤ (view s x ys).d.length", out)
        self.assertNotIn("sorry", out)

    def test_a_length_can_be_a_multiple(self):
        self.assertIn(".computed (.stored (.reg 0) 24 4 false) 0 1 2", text(LOG + COUNT + PUT.replace("length l.cap", "length 2 * l.cap")))

    def test_what_is_only_read_does_not_appear_in_the_result(self):
        out = text(LOG + "memory (l : roStruct Log @ x0) (d : rwArray U64 @ l.buf length l.cap) (v : U64 @ x1) returns void")
        after = out[out.index("structure After where"):out.index("def After.on")]
        self.assertIn("  d : List (BitVec 64)", after)
        self.assertNotIn("  l : ", after)
        self.assertIn("def Claim (model : Mem → BitVec 64 → After)", out)
        self.assertIn("back s x (model (view s x ys) (arg 64 s 1))", out)
        self.assertNotIn("theorem store_l_", out)
        self.assertIn("theorem store_d ", out)

    def test_what_may_be_null_is_an_option(self):
        out = text(LOG + COUNT + PUT)
        self.assertIn("  c : Option Count", out)
        self.assertIn("m0.c = none → cBlock.base s = 0", out)

    def test_refusals(self):
        self.refused(LOG, "no memory line")
        self.refused(PUT, "no struct line for Log")
        self.refused(LOG + LOG + COUNT + PUT, "declared twice")
        self.refused(LOG.replace("@ 16", "@ 12") + COUNT + PUT, "next at 12")
        self.refused(LOG.replace("size 32", "size 24") + COUNT + PUT, "ends at 28")
        self.refused(LOG.replace("align 8", "align 4") + COUNT + PUT, "align 4")
        self.refused(LOG + COUNT + PUT.replace("l.cap", "l.size"), "no field size")
        self.refused(LOG + COUNT + PUT.replace("@ l.buf", "@ l.cap"), "no field cap of 8 bytes")
        self.refused(LOG + COUNT + PUT.replace("(v : U64 @ x1)", "(v : U64 @ x1) (w : U32 @ x1)"), "one register")
        self.refused(LOG + COUNT + PUT.replace("(v : U64 @ x1)", "(v : U32 @ x0)"), "x0 holds an address")
        one = LOG + "memory (l : rwStruct Log @ x0) (a : rwArray U64 @ l.buf length l.cap) returns void"
        memory.read(one)
        self.refused(one.replace("returns", "(b : roArray U64 @ l.buf length l.cap) returns"), "l.buf is the address of two things")
        self.refused(one.replace("length l.cap", "length l.buf"), "its length l.buf is an address")
        self.refused(one.replace("length l.cap", "length l.next") + " position l.next in a", "its length l.next is an address")
        self.refused(one.replace("length l.cap", "length 0"), "a length of 0 elements")
        self.refused(one.replace("length l.cap", "length 0 * l.cap"), "a length of 0 elements")
        self.refused(one + " requires (m.l.cap = 0", "the brackets do not match")
        self.refused(LOG + COUNT + PUT.replace("(v :", "(c :"), "taken")
        self.refused(LOG + COUNT + PUT.replace("position l.next in d", "position l.next in c"), "c is no array")
        self.refused(LOG + COUNT + PUT.replace("position l.next in d", "position l.buf in d"), "address of something")
        self.refused(LOG + COUNT + PUT.replace("l.buf length l.cap", "c.n length l.cap"), "no field n of 8 bytes")
        self.refused(LOG + "memory (l : roStruct Log @ x0) returns void", "nothing to prove")
        for mark in ("-- /-! ## 3. -/", "-- -/ import Lean /-", "-- -/", "-- /-"):
            self.refused(LOG + COUNT + PUT + mark, "holds /- or -/")
        self.refused(LOG + "memory (l : rwStruct Log @ x9) returns void", "not an argument")
        self.refused(LOG + "memory (d : rwArray U32 @ x0 length i + n) (i : U32 @ x1) (n : U32 @ x2) returns void", "such as a start plus a count, the joint claim may fit")

    def test_requires_is_a_closed_list(self):
        base = LOG + COUNT + PUT
        ok = lambda r: self.assertIn("def allowed", text(base + " requires " + r))
        # honest requires still pass
        ok("m.l.next = 0")
        ok("m.l.cap = 0 ∧ m.d.length = 0")
        ok("(∃ i : Nat, m.l.next = i)")
        ok("∀ i < m.l.cap, 0 = 0")
        ok("∀ (i : Nat) (j : Nat), i < j → i ≤ j")   # several binder brackets
        ok("[]")                                    # a bracket at the front must not crash the write-out
        ok("m.l.cap ≠ 0#32")                          # BitVec literal, the manual's own example (memory.md)
        ok("m.l.cap ≠ 0x10#32")
        ok("m.l.cap ≠ 0x0 ∧ m.d.length < 5")
        ok("m.c.isSome")                             # an or-null argument: the pointer is there
        ok("m.c.isNone")
        ok("m.l.cap % 2 = 0")                        # an even field (the % form)
        ok("m.l.cap.toNat < 4294967296")             # a number wider than the field: write .toNat
        ok("m.l.cap.toNat ≤ m.d.length")
        self.refused(base + " requires m.c.isSome = true", "'true'", "front")      # no = true; short form says it
        self.refused(base + " requires m.c ≠ none", "'none'", "front")             # none is not allowed
        self.refused(base + " requires m.l.isSome", "isSome", "or null")           # l is not an or-null argument
        self.refused(base + " requires ∃ isSome : Nat, m.l.next = 0", "isSome")   # isSome may not be bound
        self.refused(base + " requires m.l.cap.toNat < 2 ^ 32", "'^'", "not allowed")   # write the power as a number
        self.refused(base + " requires m.l#cap = 0", "'#'", "not allowed")               # # only inside a number
        # 1a: a generated name may not be bound; a bound name is out of scope past its bracket
        self.refused(base + " requires (∃ s : Nat, s = 0) ∧ s.regs.gpr[0] = 0", "bound variable", "'s'")
        self.refused(base + " requires (∃ i : Nat, i = 0) ∧ i = 0", "'i'", "front")
        # 1b: a field or a keyword at the front of a term is refused; names come only after a dot
        self.refused(base + " requires m.l.cap = 0 axiom size", "'axiom'", "front")
        self.refused(base + " requires m.l.cap = 0 sorry", "'sorry'", "front")
        self.refused(base + " requires open m", "'open'", "front")
        # 1c: ASCII only (an Arabic-Indic digit is not a number here)
        self.refused(base + " requires m.l.cap < ٣", "٣", "not allowed")

    def test_every_real_requires_passes(self):
        """A later tightening of the token list may not silently refuse a `requires` the manual, the
        examples or our kept descriptions use. Every one of them must still pass."""
        root = pathlib.Path(__file__).resolve().parents[2]
        # the manual: each `requires ...` shown in docs/by-hand/memory.md, against this file's example
        # structs (Log, Count and the arguments l, c, d, v of PUT, which the manual also uses).
        man = (root / "docs/by-hand/memory.md").read_text(encoding="utf-8")
        spans = [sp[len("requires "):] for sp in re.findall(r"`([^`]*)`", man) if sp.startswith("requires ")]
        self.assertTrue(spans, "found no `requires` line in docs/by-hand/memory.md")   # a source of 0 must fail
        self.assertIn("m.l.cap ≠ 0#32", spans)       # the line-30 example, word for word
        # (no manual or kept `requires` is refused on purpose today; if one ever is -- e.g. a `^` power --
        #  it must be listed here with its reason, never dropped from the scan silently.)
        for r in spans:
            with self.subTest(manual=r):
                text(LOG + COUNT + PUT + " requires " + r)      # must not raise
        # our kept memory descriptions (.mem): each must still generate, with its own `requires` if any
        mems = sorted(root.glob("docs/**/*.mem")) + sorted(root.glob("tools/**/*.mem"))
        self.assertTrue(mems, "no .mem description found")
        for mem in mems:
            with self.subTest(mem=mem.name):
                source = mem.read_text(encoding="utf-8")
                writer = memory.Writer("f", memory.read(source), source, "R")
                # The bytes of a constant table come from the program file, which is not here: zeros in their place.
                writer.bytes = {t.name: (4096 * (i + 1), bytes(t.size * t.count)) for i, t in enumerate(writer.m.constants)}
                writer.text()                                   # must not raise

    def test_an_array_behind_a_struct_that_may_be_null(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        box = "struct Box size 8 align 8 [p : U64 @ 0]\n"
        # Read-only array behind an or-null struct (factor 1).
        ro = LOG + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0"
        out = text(ro)
        self.assertIn("theorem Call.d_at (call : Call E s m0) {y : Log} (there : m0.l = some y) : y.buf = itemAt s dArray 0 :=", out)
        self.assertIn("theorem Call.d_count (call : Call E s m0) {y : Log} (there : m0.l = some y) : m0.d.length = y.cap.toNat :=", out)
        self.assertIn("theorem Call.d_none (call : Call E s m0) (none : m0.l = none) : m0.d = [] := by", out)
        self.assertIn("l_null : m0.l = none → lBlock.base s = 0", out)
        self.assertNotIn("sorry", out)
        # Writable struct and array behind an or-null struct.
        rw = LOG + "memory (l : rwStruct Log @ x0 or null) (d : rwArray U64 @ l.buf length l.cap) returns void"
        out_rw = text(rw)
        self.assertIn("Call.d_at (call : Call E s m0) {y : Log} (there : m0.l = some y)", out_rw)
        self.assertIn("Call.d_none (call : Call E s m0) (none : m0.l = none) : m0.d = []", out_rw)
        self.assertIn("theorem store_d ", out_rw)
        self.assertIn("def Claim (model : Mem → Mem)", out_rw)
        # Read-only or-null struct with writable array.
        rorw = LOG + "memory (l : roStruct Log @ x0 or null) (d : rwArray U64 @ l.buf length l.cap) returns void"
        out_rorw = text(rorw)
        after = out_rorw[out_rorw.index("structure After where"):out_rorw.index("def After.on")]
        self.assertIn("  d : List (BitVec 64)", after)
        self.assertNotIn("  l : ", after)
        self.assertIn("theorem Call.d_none ", out_rorw)
        # Length with a factor (> 1) behind an or-null struct.
        fac = ro.replace("length l.cap", "length 2 * l.cap")
        out_fac = text(fac)
        self.assertIn("m0.d.length = 2 * y.cap.toNat", out_fac)
        self.assertIn("computed_count call.d_given (call.l_given y there)", out_fac)
        self.assertIn("Amount.stored lBlock.place 24 4 false", out_fac)
        self.assertIn("theorem Call.d_none ", out_fac)
        # Nested or-null structs emit Call.d_none_<ancestor> for each or-null ancestor, and not for non-null ones.
        nest2 = box + LOG + "memory (b : roStruct Box @ x0 or null) (l : roStruct Log @ b.p or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0"
        out_n2 = text(nest2)
        self.assertIn("theorem Call.d_none (call : Call E s m0) (none : m0.l = none) : m0.d = []", out_n2)
        self.assertIn("theorem Call.d_none_b (call : Call E s m0) (absent : m0.b = none) : m0.d = []", out_n2)
        nest3 = box + LOG + ("memory (a : roStruct Box @ x0 or null) (b : roStruct Box @ a.p or null) "
                             "(l : roStruct Log @ b.p or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0")
        out_n3 = text(nest3)
        self.assertIn("theorem Call.d_none ", out_n3)
        self.assertIn("theorem Call.d_none_b ", out_n3)
        self.assertIn("theorem Call.d_none_a ", out_n3)
        mixed = box + LOG + "memory (b : roStruct Box @ x0) (l : roStruct Log @ b.p or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0"
        out_mix = text(mixed)
        self.assertIn("theorem Call.d_none ", out_mix)
        self.assertNotIn("Call.d_none_b", out_mix)
        # --example builds a call where the struct is there and the array is non-empty (direct, factor, and nested).
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        for src_ex, expect in ((ro, "def structs_ : Ins blocks := ((some l_is), ())"),
                               (fac, "(amount_length l_given l_cap).trans (by decide)"),
                               (nest2, "def structs_ : Ins blocks := ((some b_is), (some l_is), ())")):
            w = memory.Writer("f", memory.read(src_ex), src_ex, "R")
            w.text()
            ex = memory_example.write(w, fn, {})
            # Behind `end Example` the plain name would be the theorem of Memory.lean.
            used = " ".join(("Example." if t.struct and t.null else "") + f"{t.name}_there" for t in w.all)
            self.assertIn("Example.", used)
            self.assertIn(f"(areas_ {used})", ex.split("end Example")[1])
            self.assertIn(expect, ex)
            self.assertIn("theorem d_given : ArrayGiven dArray machine start d_is", ex)

    def test_an_end_pointer(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        d = "memory (d : roArray U64 @ x0 endAt x1) returns U64 @ x0"
        self.assertIn("s.regs.gpr[1] = itemAt s dArray m0.d.length", memory.Writer("f", memory.read(d), d, "R").text())
        self.assertIn("If both addresses are equal, d has no elements.", memory.signed_lengths(memory.read(d))[0])
        self.assertIn("above 2^55", memory.signed_lengths(memory.read(d))[0])
        w = memory.Writer("f", memory.read(d), d, "R")
        w.text()
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        self.assertIn("arg 64 start 1 = 0x100000028#64", memory_example.write(w, fn, {"d.length": 5}))      # 5 elements behind 2^32
        for old, new, said in (("roArray", "outArray", "an outArray with `endAt` is not supported yet"), ("x1)", "x0)", "x0 holds the address behind its last element"),
                               ("x1)", "x1) (n : U64 @ x1)", "x1 holds the address behind its last element"), ("x1)", "x1) (e : roArray U8 @ x2 endAt x1)", "two arrays end at x1"),
                               ("x1)", "n) (n : U64 @ x1)", "only with a register"), ("x1)", "x9)", "only with a register"), ("x1)", "x1 or null)", "only with a register"),
                               ("returns U64 @ x0", "returns U64 @ x0 variables rw count : U64", "`variables` together with `endAt`")):
            with self.subTest(new=new):
                self.refused(d.replace(old, new), said)

    def test_the_reader_is_told_what_null_means_for_an_array(self):
        box = "struct Box size 8 align 8 [p : U64 @ 0]\n"
        said = lambda line: memory.behind_null(memory.read(box + LOG + line))
        one, = said("memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0")
        self.assertIn("If l is NULL, d has no elements.", one)
        self.assertIn("the address in l.buf is 0", one)
        two, = said("memory (b : roStruct Box @ x0 or null) (l : roStruct Log @ b.p or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0")
        self.assertIn("If one of b, l is NULL, d has no elements.", two)
        mixed, = said("memory (b : roStruct Box @ x0) (l : roStruct Log @ b.p or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0")
        self.assertIn("If l is NULL, d has no elements.", mixed)
        self.assertEqual(said("memory (l : roStruct Log @ x0) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0"), [])

    def test_refusals_for_an_array_behind_a_struct_that_may_be_null(self):
        box = "struct Box size 8 align 8 [p : U64 @ 0]\n"
        # Fixed length, register length, length in another non-null or or-null struct behind an or-null struct are all refused.
        self.refused(LOG + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ l.buf length 4) returns U64 @ x0",
                     "may be NULL", "must take its length from a field of l")
        self.refused(LOG + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ l.buf length n) (n : U64 @ x1) returns U64 @ x0",
                     "may be NULL", "must take its length from a field of l")
        self.refused(LOG + COUNT + "memory (l : roStruct Log @ x0 or null) (c : roStruct Count @ x1) (d : roArray U64 @ l.buf length c.n) returns U64 @ x0",
                     "may be NULL", "must take its length from a field of l")
        self.refused(LOG + COUNT + "memory (l : roStruct Log @ x0 or null) (c : roStruct Count @ x1 or null) (d : roArray U64 @ l.buf length c.n) returns U64 @ x0",
                     "may be NULL", "must take its length from a field of l")
        # Length in an or-null struct for an array in a register or behind another non-null struct is refused.
        self.refused(LOG + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ x1 length l.cap) returns U64 @ x0",
                     "a length in l, which may be NULL, is allowed only for an array behind l")
        self.refused(LOG + "memory (a : roStruct Log @ x0) (l : roStruct Log @ x1 or null) (d : roArray U64 @ a.buf length l.cap) returns U64 @ x0",
                     "a length in l, which may be NULL, is allowed only for an array behind l")
        # Position into an array behind an or-null struct is refused.
        self.refused(LOG + "memory (a : roStruct Log @ x0) (l : roStruct Log @ x1 or null) (d : roArray U64 @ l.buf length l.cap) returns U64 @ x0 position a.next in d",
                     "stands behind l, which may be NULL", "not supported")
        # Struct behind an or-null struct without `or null` is refused.
        self.refused(box + LOG + "memory (b : roStruct Box @ x0 or null) (l : roStruct Log @ b.p) returns U64 @ x0",
                     "write `or null` for it, too")

    def test_a_written_position_gets_the_second_statement(self):
        out = text(LOG + COUNT + PUT)
        self.assertIn("(let r := (model (view s x ys) (arg 64 s 1)).2; r.l.next ≤ r.d.length)", out)
        self.assertIn("theorem within ", out)
        self.assertNotIn("Within", text(LOG + COUNT + PUT.replace("rwStruct Log", "roStruct Log")))      # not written: nothing to say
        self.assertNotIn("Within", text(LOG + COUNT + PUT.replace(" position l.next in d", "")))

    def test_the_claim_does_not_read_the_memory_of_the_state(self):
        """`Certified.named`: two states with the same arguments and contents have the same claim, whatever their memories hold."""
        out = text(LOG + COUNT + PUT)
        claim = out[out.index("/-! ## 2. The claim"):out.index("/-! ## 3. ")]
        for word in ("place.address", "itemAt s", "memory s", ".base s"):
            self.assertNotIn(word, claim.replace("`itemAt` counts", ""))
        self.assertIn("def dStart (_ : State) (x : Ins blocks) : BitVec 64 := x.1.2.1[0]", claim)
        self.assertIn("theorem named ", out)

    def test_the_example_of_a_long_function(self):
        """Above LONG instructions the list stands in blocks and Lean is asked for each; up to LONG the text is the old one."""
        from types import SimpleNamespace
        from tools.open_door import long_code, memory_example
        source = LOG + COUNT + PUT

        def example(count):
            writer = memory.Writer("f", memory.read(source), source, "R")
            writer.text()
            return memory_example.write(writer, SimpleNamespace(pc=0x10000ff0, words=list(range(1, count + 1))), {})
        short, long = example(long_code.LONG), example(long_code.LONG + 1)
        for word in ("PlatformWords", "code_words", "sitesFrom"):
            self.assertNotIn(word, short)
            self.assertIn(word, long)
        self.assertIn("theorem mapped : (Platform.Linked.valid mapping page sites stopPC &&", short)
        self.assertNotIn("Platform.Linked.valid mapping page sites stopPC &&", long)
        # Each instruction once, in its order; the last block holds the one that is left.
        found = [int(x, 16) for line in long.splitlines() if line.startswith("def code_") and ":= [" in line for x in line.split(":= [")[1][:-1].split(", ")]
        self.assertEqual(found, list(range(1, long_code.LONG + 2)))
        self.assertIn(f"def code_{long_code.LONG} : List (BitVec 32) := [{long_code.LONG + 1:#010x}]", long)
        for a in long_code.starts(long_code.LONG + 1):
            self.assertIn(f"theorem allowed_{a} : code_{a}.all Static.staticCheck = true := by decide +kernel", long)
        self.assertIn("mapping.pagesOK 268435456 2 = true", long)       # The code begins 16 bytes before the end of a page.
        self.assertIn(":= Steps.f.decoded.trans ", long)              # By its full name: the example doesn't open the namespace of the paths.
        with self.assertRaises(ValueError):
            long_code.checked(0x2ff0, 300, 0x3000)                      # The end address lies inside the code.

    def test_the_example_call(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        source = LOG + COUNT + PUT
        writer = memory.Writer("f", memory.read(source), source, "R")
        writer.text()
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        out = memory_example.write(writer, fn, {"l.cap": 5, "l.next": 4})
        # l at 2^32, c behind it, d on the next multiple of 16; the position is the address of element 4
        self.assertIn("(#v[0x100000020#64], #v[0x100000030#64], #v[0x100000050#64], #v[0x5#32], ())", out)
        self.assertIn("def structs_ : Ins blocks := (l_is, (some c_is), ())", out)      # the counter is there: no area without bytes
        with self.assertRaises(SystemExit) as stop:
            memory_example.write(writer, fn, {"l.nix": 1})
        self.assertIn("no such number", str(stop.exception))
        # A field that points to a struct (or null or not) or an array of the memory line may not be set with --value.
        for field, target in (("l.buf", "d"), ("l.full", "c")):
            with self.subTest(pointer_field=field):
                with self.assertRaises(SystemExit) as stop:
                    memory_example.write(writer, fn, {field: 0})
                msg = str(stop.exception)
                self.assertIn(field, msg)
                self.assertIn(target, msg)
                self.assertIn("sets this address itself", msg)
        box = "struct Box size 8 align 8 [child : U64 @ 0]\n" + COUNT + "memory (b : roStruct Box @ x0) (ch : roStruct Count @ b.child) returns U32 @ x0"
        wbox = memory.Writer("f", memory.read(box), box, "R")
        wbox.text()
        for val in (0, 16):
            with self.subTest(b_child=val):
                with self.assertRaises(SystemExit) as stop:
                    memory_example.write(wbox, fn, {"b.child": val})
                self.assertIn("b.child", str(stop.exception))
                self.assertIn("sets this address itself", str(stop.exception))

    def test_the_library_holds_the_helper_theorems_that_lean_would_write(self):
        """Lean writes a helper theorem of the library into the first file that needs it. In two Memory.lean files it would be declared twice."""
        rules = (check.ROOT / "CertiFFI/Card/Entry/CallSafety/MemoryValues.lean").read_text(encoding="utf-8")
        for name in ("blockObj.congr_simp", "blockObj.eq_1", "maybeObj.congr_simp", "maybeObj.eq_1", "maybeObj.eq_2", "fillObj.congr_simp", "fillObj.eq_1"):
            self.assertRegex(rules, rf"(?m)^(?!.*`{re.escape(name)}`).*\b{re.escape(name)}\b", name)

    def test_names_that_lean_reads_itself(self):
        out = text(LOG.replace("next", "end") + COUNT.replace("last", "at") + PUT.replace("l.next", "l.end"))
        for piece in ("  «end» : Nat", "  «at» : BitVec 32", "{ m.l with «end» := k }", "r.l.«end» ≤ r.d.length", "theorem load_l_end "):
            self.assertIn(piece, out)
        self.assertIsNone(re.search(r"\w«", out))                                  # not p_l_«end»: Lean reads that as two names
        self.assertIsNone(re.search(r"\.(end|at)\b", out[out.index("-/"):]))      # behind the head, which repeats the description
        self.refused(LOG.replace("struct Log", "struct State") + COUNT + PUT.replace("rwStruct Log", "rwStruct State"), "struct State", "another name")

    def test_signed_32bit_and_factored_lengths(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        box = "struct Box size 8 align 8 [p : U64 @ 0]\n"

        # Existing forms stay without MemoryAmounts.
        u64 = text("memory (d : rwArray U64 @ x0 length n) (n : U64 @ x1) returns void")
        self.assertIn("abbrev dArray : ArrayArg := ⟨8, .reg 0, .reg 1, .update⟩", u64)
        self.assertNotIn("MemoryAmounts", u64)
        self.assertIn("theorem Call.d_count (call : Call E s m0) : m0.d.length = (arg 64 s 1).toNat :=", u64)
        ufac = text(LOG + "memory (l : roStruct Log @ x0) (d : roArray U64 @ l.buf length 2 * l.cap) returns U64 @ x0")
        self.assertIn(".computed (.stored (.reg 0) 24 4 false) 0 1 2", ufac)
        self.assertNotIn("MemoryAmounts", ufac)

        # Register lengths: U32, I32, I64 without factor, and U64/U32/I32/I64 with factor 2.
        reg_cases = [
            ("U32", 1, 32, "false", "(arg 32 s 1).toNat", "computed_reg_count_one", "amount_reg_unsigned", "arg_of_64 (w := 32)"),
            ("I32", 1, 32, "true", "(arg 32 s 1).toInt.toNat", "computed_reg_signed_count_one", "amount_reg_signed", "arg_of_64 (w := 32)"),
            ("I64", 1, 64, "true", "(arg 64 s 1).toInt.toNat", "computed_reg_signed_count_one", "amount_reg_signed", "number1"),
            ("U64", 2, 64, "false", "2 * (arg 64 s 1).toNat", "computed_reg_count", "amount_reg_unsigned", "number1"),
            ("U32", 2, 32, "false", "2 * (arg 32 s 1).toNat", "computed_reg_count", "amount_reg_unsigned", "arg_of_64 (w := 32)"),
            ("I32", 2, 32, "true", "2 * (arg 32 s 1).toInt.toNat", "computed_reg_signed_count", "amount_reg_signed", "arg_of_64 (w := 32)"),
            ("I64", 2, 64, "true", "2 * (arg 64 s 1).toInt.toNat", "computed_reg_signed_count", "amount_reg_signed", "number1"),
        ]
        for ty, fac, bits, signed, rhs, lemma, ex_lemma, ex_arg in reg_cases:
            with self.subTest(reg=ty, fac=fac):
                len_s = f"{fac} * n" if fac > 1 else "n"
                src = f"memory (d : roArray U64 @ x0 length {len_s}) (n : {ty} @ x1) returns U64 @ x0"
                w = memory.Writer("f", memory.read(src), src, memory.RULES)
                out = w.text()
                self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", out)
                self.assertIn(f"abbrev dArray : ArrayArg := ⟨8, .reg 0, .computed (.reg 1 {bits} {signed}) 0 1 {fac}, .read⟩", out)
                self.assertIn(f"theorem Call.d_count (call : Call E s m0) : m0.d.length = {rhs} := {lemma} call.d_given", out)
                self.assertNotIn("sorry", out)
                memory.compared("f", out)
                ex = memory_example.write(w, fn, {})
                self.assertIn(ex_lemma, ex)
                self.assertIn(ex_arg, ex)
                self.assertEqual(ex.count("theorem d_"), 3 * fac + 3)  # d_there, d_0..d_{3*fac-1}, d_whole, d_given

        # Signed struct fields (I32, I64), non-null and or-null (including nested or-null), with and without factor.
        for ty, sz in (("I32", 4), ("I64", 8)):
            st = f"struct S size 16 align 8 [buf : U64 @ 0, cap : {ty} @ 8]\n"
            for fac in (1, 2):
                len_s = f"{fac} * l.cap" if fac > 1 else "l.cap"
                pref = f"{fac} * " if fac > 1 else ""
                lemma = "computed_stored_signed_count_one" if fac == 1 else "computed_stored_signed_count"
                with self.subTest(field=ty, fac=fac, null=False):
                    src = st + f"memory (l : roStruct S @ x0) (d : roArray U64 @ l.buf length {len_s}) returns U64 @ x0"
                    w = memory.Writer("f", memory.read(src), src, memory.RULES)
                    out = w.text()
                    self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", out)
                    self.assertIn(f".computed (.stored (.reg 0) 8 {sz} true) 0 1 {fac}", out)
                    self.assertIn(f"m0.d.length = {pref}m0.l.cap.toInt.toNat", out)
                    self.assertIn(lemma, out)
                    memory.compared("f", out)
                    ex = memory_example.write(w, fn, {})
                    self.assertIn("amount_stored_signed l_given l_cap", ex)
                with self.subTest(field=ty, fac=fac, null=True):
                    src = box + st + (f"memory (b : roStruct Box @ x0 or null) (l : roStruct S @ b.p or null) "
                                      f"(d : roArray U64 @ l.buf length {len_s}) returns U64 @ x0")
                    w = memory.Writer("f", memory.read(src), src, memory.RULES)
                    out = w.text()
                    self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryAmounts", out)
                    self.assertIn(f"theorem Call.d_count (call : Call E s m0) {{y : S}} (there : m0.l = some y) : m0.d.length = {pref}y.cap.toInt.toNat :=", out)
                    self.assertIn(lemma, out)
                    self.assertIn("theorem Call.d_none (call : Call E s m0) (none : m0.l = none) : m0.d = [] :=", out)
                    self.assertIn("computed_stored_none call.d_given (call.l_null none)", out)
                    self.assertIn("theorem Call.d_none_b (call : Call E s m0) (absent : m0.b = none) : m0.d = [] := by", out)
                    memory.compared("f", out)
                    ex = memory_example.write(w, fn, {})
                    self.assertIn("amount_stored_signed l_given l_cap", ex)

    def test_what_check_says_about_a_length_with_a_sign(self):
        said = lambda text: memory.signed_lengths(memory.read(text))
        self.assertEqual(said("memory (d : roArray U64 @ x0 length n) (n : I32 @ x1) returns void"), ["n is a number with a sign here. If it is negative, d has no elements."])
        self.assertEqual(said("memory (d : roArray U64 @ x0 length 2 * n) (n : I64 @ x1) returns void"), ["n is a number with a sign here. If it is negative, d has no elements."])
        self.assertEqual(said("struct S size 16 align 8 [p : U64 @ 0, n : I32 @ 8]\nmemory (q : roStruct S @ x0) (d : roArray U64 @ q.p length q.n) returns void"),
                         ["q.n is a number with a sign here. If it is negative, d has no elements."])
        for line in ("memory (d : roArray U64 @ x0 length n) (n : U32 @ x1) (c : I32 @ x2) returns void", "memory (d : roArray U64 @ x0 length n) (n : U64 @ x1) returns void",
                     "memory (d : roArray U64 @ x0 length 16) returns void"):
            self.assertEqual(said(line), [])

    def test_refusals_for_signed_and_register_lengths(self):
        # 8-bit and 16-bit register lengths are refused (signed or unsigned, with or without factor).
        for ty, bits in (("U8", 8), ("I8", 8), ("U16", 16), ("I16", 16)):
            for len_s in ("n", "2 * n"):
                self.refused(f"memory (d : roArray U64 @ x0 length {len_s}) (n : {ty} @ x1) returns U64 @ x0",
                             "a length in a register must be 32 or 64 bits", f"not {bits} bits")
        # Factor 0 and factor > 65536 are refused for register and signed field lengths.
        self.refused("memory (d : roArray U64 @ x0 length 0 * n) (n : I32 @ x1) returns U64 @ x0", "a length of 0 elements")
        self.refused("memory (d : roArray U64 @ x0 length 65537 * n) (n : I32 @ x1) returns U64 @ x0", "a factor above 65536 is not allowed")
        ilog = LOG.replace("cap : U32", "cap : I32")
        self.refused(ilog + "memory (l : roStruct Log @ x0) (d : roArray U64 @ l.buf length 65537 * l.cap) returns U64 @ x0",
                     "a factor above 65536 is not allowed")
        # Register length behind an or-null struct and signed field in an or-null struct for a register array are refused.
        self.refused(ilog + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ l.buf length n) (n : I32 @ x1) returns U64 @ x0",
                     "must take its length from a field of l")
        self.refused(ilog + "memory (l : roStruct Log @ x0 or null) (d : roArray U64 @ x1 length l.cap) returns U64 @ x0",
                     "allowed only for an array behind l")

    def test_the_command_writes_one_file(self):
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            (folder / "m").write_text(LOG + COUNT + PUT)
            root = pathlib.Path(__file__).resolve().parents[2]
            done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.memory", "--function", "f", "--memory", str(folder / "m"),
                                   "--out", str(folder / "out")], cwd=root, text=True, capture_output=True)
            self.assertEqual(done.returncode, 0, done.stderr)
            self.assertIn("The statement itself is not proved yet", done.stdout)
            files = [p.relative_to(folder / "out").as_posix() for p in (folder / "out").rglob("*") if p.is_file()]
            self.assertEqual(files, ["OpenDoor/f/Memory.lean"])

    PRICE = COUNT + "memory (c : rwStruct Count @ x0) (kind : U32 @ x1) returns U32 @ x0 constants price : U16 length 4"

    def with_bytes(self, source, **found):
        w = memory.Writer("f", memory.read(source), source, memory.RULES)
        w.bytes = found
        return w.text()

    def test_constants_of_the_program_file(self):
        out = self.with_bytes(self.PRICE, price=(0x10000200, (3, 0, 10, 0, 25, 0, 70, 0)))
        self.assertIn("def price_ : Constant := ⟨0x10000200, [3, 0, 10, 0, 25, 0, 70, 0]⟩", out)
        self.assertIn("def price (i : Nat) : BitVec 16 := price_.word (2 * i) 2", out)
        self.assertIn("  WorksWith [] 0#64 [price_] code [] blocks arrays [] [] false 18 (.bits 0 0 32) [] allowed (fun _ _ _ => 0) none (value model)", out)
        self.assertIn("(hi : i < 4)", out)
        self.assertNotIn("sorry", out)
        # `check` writes the file again from its head. The bytes come from the file; the judge compares them with the program.
        self.assertEqual(memory.compared("f", out)[0], self.PRICE.splitlines())
        for old, new in (("price_.word (2 * i) 2", "price_.word (2 * i + 2) 2"), ("(hi : i < 4)", "(hi : i < 5)"), ("0#64 [price_] code", "0#64 [] code")):
            self.assertIn(old, out.split(memory.THEN)[0] if "hi" not in old else out)
            if "hi" not in old:
                with self.assertRaises(SystemExit):
                    memory.compared("f", out.replace(old, new))

    def test_constants_that_are_refused(self):
        for new, *words in (("price : U16 length 0", "no entry"), ("price : U16 length 4, price : U8 length 1", "stands there twice"),
                            ("c : U16 length 4", "the name c is taken"), ("kind : U16 length 4", "the name kind is taken"), ("model : U16 length 4", "the name model is taken"),
                            ("price : U12 length 4", "for a table of the program file"), ("price : U16", "for a table of the program file"), ("arg : U16 length 4", "the name arg is taken")):
            source = self.PRICE.replace("price : U16 length 4", new)
            with self.assertRaises(SystemExit, msg=new) as stop:
                memory.read(source)
            for w in words:
                self.assertIn(w, str(stop.exception))
        for more in ("stack 16 assumes g",):
            self.refused(self.PRICE.replace("@ x0 constants", f"@ x0 {more} constants"), "is not supported yet")
        self.refused(self.PRICE, "needs the program file")

    def test_bytes_of_constants_that_do_not_fit(self):
        for found, *words in (((0x10000200, (1, 2)), "has 2 bytes in the program file"), ((0x10000201, (0,) * 8), "no multiple of 2")):
            with self.assertRaises(SystemExit) as stop:
                self.with_bytes(self.PRICE, price=found)
            self.assertIn(words[0], str(stop.exception))
        with self.assertRaises(SystemExit) as stop:
            self.with_bytes(self.PRICE + ", part : U8 length 2", price=(0x10000200, (0,) * 8), part=(0x10000206, (0, 0)))
        self.assertIn("price and part share bytes", str(stop.exception))

    def test_a_name_in_the_program_file(self):
        m = memory.read(self.PRICE.replace("price :", "sizes = CSWTCH.5 :"))
        self.assertEqual([(c.name, c.source, c.size, c.count) for c in m.constants], [("sizes", "CSWTCH.5", 2, 4)])
        self.assertEqual(memory.read(self.PRICE.replace("price :", "sizes = 0x10000200 :")).constants[0].source, 0x10000200)

    def test_a_gap_at_a_vector_register_has_a_message(self):
        """ldp q0, q1, [x1]; stp q0, q1, [x0]; ret. The description has no x1."""
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            (folder / "m").write_text(LOG + "memory (l : rwStruct Log @ x0) returns void")
            (folder / "elf").write_bytes(laid({"f": (0xAD400420, 0xAD000400, RET), "g": (RET,)}))
            for function, more, status in (("f", (), 1), ("g", (), 0), ("g", ("--example",), 0)):
                (folder / "out/OpenDoor").mkdir(parents=True, exist_ok=True)
                done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.memory", "--elf", str(folder / "elf"), "--function", function,
                                       "--memory", str(folder / "m"), "--out", str(folder / "out"), *more],
                                      cwd=pathlib.Path(__file__).resolve().parents[2], text=True, capture_output=True)
                self.assertEqual("the function reads x1, but the memory line has no argument there" in done.stderr, bool(status), done.stderr)
                self.assertNotIn("Traceback", done.stderr)
                self.assertEqual(done.returncode, status, done.stderr)
                self.assertEqual((folder / "out/OpenDoor" / function / "Memory.lean").exists(), not status)
                if not status:                                       # `check` refuses `theorem result : Claim model`
                    self.assertIn("theorem result : Works code [] blocks", done.stdout)

    def test_forms2_limits_and_refusals(self):
        S = "struct S size 4 align 4 [a : U32 @ 0]\n"
        # 04: assumed function with pointer and number in the same register
        with self.assertRaises(SystemExit) as stop:
            memory.assumable("f", memory.read(COUNT + "memory (c : rwStruct Count @ x0) (self : U64 @ x0) returns U64 @ x0"))
        self.assertIn("holds both an address and the number self", str(stop.exception))
        # 06: at most 8 structs (Works.headerSound)
        eight = " ".join(f"(s{i} : roStruct S @ x{i})" for i in range(8))
        memory.read(S + f"memory {eight} returns U32 @ x0")
        nine = eight + " (s8 : roStruct S @ s0.a)"
        self.refused("struct S size 8 align 8 [a : U64 @ 0]\nmemory " + nine + " returns U32 @ x0", "9 structs: the library supports at most 8")
        # 07: struct size limit 65536 (Block.sound)
        memory.read("struct Ok size 65536 align 4 [a : U32 @ 0]\nmemory (st : roStruct Ok @ x0) returns U32 @ x0")
        self.refused("struct Big size 65544 align 8 [a : U64 @ 0]\nmemory (st : roStruct Big @ x0) returns U64 @ x0", "larger than 65536")
        # 08: array length in a register that already holds an address (oneRole)
        self.refused("memory (a : roArray U32 @ x0 length n) (n : U64 @ x0) returns U32 @ x0", "its length n is in x0, which holds an address")
        # 09: calls and assumes together refused in read() (so --example also gives the right message)
        self.refused(COUNT + "memory (c : rwStruct Count @ x0) returns void stack 16 calls g assumes h", "`calls` and `assumes` in one function are not supported together yet")


    def test_out_struct_generation_and_example(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        meter = "struct Meter size 16 align 8 [used : U64 @ 0, limit : U64 @ 8]\n"
        src = meter + "memory (c : outStruct Meter @ x0) (limit : U64 @ x1) returns void"
        out = text(src)
        self.assertIn("abbrev cBlock : Block := ⟨.reg 0, 16, 8, [⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩], .fill, false, false⟩", out)
        self.assertIn("def fillObjects", out)
        self.assertIn("abbrev FillHere", out)
        self.assertIn("FillHolds.empty s cBlock", out)
        self.assertIn("theorem store_c_used", out)
        self.assertIn("now.storeFill", out)
        self.assertIn("theorem store_c_used_limit", out)
        self.assertIn("theorem finish_fill", out)
        self.assertNotIn("theorem load_c_", out)
        self.assertNotIn("sorry", out)
        # Mixed roStruct + outStruct: After contains only the outStruct.
        src_mix = meter + "memory (r : roStruct Meter @ x0) (o : outStruct Meter @ x1) returns void"
        out_mix = text(src_mix)
        after = out_mix[out_mix.index("structure After where"):out_mix.index("def After.on")]
        self.assertIn("  o : Meter", after)
        self.assertNotIn("  r : ", after)
        self.assertIn("theorem load_r_used", out_mix)
        self.assertNotIn("theorem load_o_", out_mix)
        # Example call for outStruct needs no field read proofs for it.
        writer = memory.Writer("f", memory.read(src), src, "R")
        writer.text()
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        ex = memory_example.write(writer, fn, {})
        self.assertIn("rcases h with h | h <;> cases h", ex)
        self.assertNotIn("theorem c_used", ex)

    def test_out_struct_not_beside_assumed(self):
        # outStruct with assumes is still refused; outStruct with constants is now supported.
        head = "struct Meter size 16 align 8 [used : U64 @ 0, limit : U64 @ 8]\nmemory (c : outStruct Meter @ x0) returns void "
        for tail in ("stack 32 assumes third", "stack 32 calls other assumes third"):
            self.refused(head + tail, "an outStruct together with `assumes` is not supported yet")
        out = self.with_bytes(head + "constants price : U16 length 4", price=(0x10000200, (3, 0, 5, 0, 8, 0, 13, 0)))
        self.assertIn("constantObj 0 price_", out)
        self.assertIn("theorem load_price (call : Call E s m0) {ws_c : List WrittenField} (now : FillHere s m0 m ws_c V)", out)

    def test_out_struct_refusals(self):
        meter = "struct Meter size 16 align 8 [used : U64 @ 0, limit : U64 @ 8]\n"
        # outStruct ... or null refused.
        self.refused(meter + "memory (c : outStruct Meter @ x0 or null) returns void", "outStruct ... or null", "not supported")
        # Pointer, array length, and position from an outStruct field refused.
        self.refused(LOG + COUNT + "memory (l : outStruct Log @ x0) (c : roStruct Count @ l.full) returns void",
                     "outStruct", "no initial value")
        self.refused(LOG + "memory (l : outStruct Log @ x0) (d : rwArray U64 @ x1 length l.cap) returns void",
                     "outStruct", "no initial value")
        self.refused(LOG + "memory (l : outStruct Log @ x0) (d : rwArray U64 @ x1 length 4) returns void position l.next in d",
                     "outStruct", "no initial value")
        # requires referencing an outStruct refused, while a field of a non-outStruct sharing the name still passes.
        self.refused(meter + "memory (c : outStruct Meter @ x0) returns void requires m.c.used = 0",
                     "outStruct", "no initial value")
        self.refused(meter + "memory (a : roStruct Meter @ x0) (c : outStruct Meter @ x1) returns void requires m.a.used = m.c.used",
                     "outStruct", "no initial value")
        same_field = "struct Box size 8 align 8 [c : U64 @ 0]\n" + meter
        self.assertIn("def allowed", text(same_field + "memory (b : roStruct Box @ x0) (c : outStruct Meter @ x1) returns void requires m.b.c = 0"))


    def test_out_array_generation_and_example(self):
        from types import SimpleNamespace
        from tools.open_door import memory_example
        src = "memory (a : outArray U64 @ x0 length 2) (x : U64 @ x1) returns void"
        out = text(src)
        self.assertIn("abbrev aArray : ArrayArg := ⟨8, .reg 0, .fixed 2, .fill⟩", out)
        self.assertIn("def fillObjects", out)
        self.assertIn("abbrev FillHere", out)
        self.assertIn("FillArrayHolds.empty s aArray m0.a.length", out)
        self.assertIn("theorem store_a ", out)
        self.assertIn("now.storeFillArray", out)
        self.assertIn("theorem store_a_two ", out)
        self.assertIn("theorem finish_fill", out)
        self.assertIn("now.finishFillArray", out)
        self.assertNotIn("theorem load_a", out)
        self.assertNotIn("sorry", out)
        # Mixed roStruct + outArray: After contains only the outArray.
        meter = "struct Meter size 16 align 8 [used : U64 @ 0, limit : U64 @ 8]\n"
        src_mix = meter + "memory (c : roStruct Meter @ x0) (o : outArray U32 @ x1 length 4) returns void"
        out_mix = text(src_mix)
        after = out_mix[out_mix.index("structure After where"):out_mix.index("def After.on")]
        self.assertIn("  o : List (BitVec 32)", after)
        self.assertNotIn("  c : ", after)
        self.assertIn("theorem load_c_used", out_mix)
        self.assertNotIn("theorem load_o", out_mix)
        # Dynamic-length outArray uses prefixObj / storePrefix / finishPrefix.
        src_dyn = "memory (a : outArray U64 @ x0 length n) (n : U64 @ x1) (x : U64 @ x2) returns void"
        out_dyn = text(src_dyn)
        self.assertIn("prefixObj s aArray m0.a.length ys_a", out_dyn)
        self.assertIn("PrefixHolds.empty s aArray m0.a.length", out_dyn)
        self.assertIn("now.storePrefix", out_dyn)
        self.assertIn("now.finishPrefix", out_dyn)
        self.assertNotIn("theorem load_a", out_dyn)
        # Example call for outArray needs no element read proofs.
        writer = memory.Writer("f", memory.read(src), src, "R")
        writer.text()
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        ex = memory_example.write(writer, fn, {})
        self.assertIn("rcases h with h | h <;> cases h", ex)
        self.assertNotIn("readable a_whole", ex)
        self.assertNotIn("theorem a_0", ex)

    def test_example_data_checked_by_pages(self):
        # Above 64 bytes of data the example call asks once for each page, not once for each byte.
        from types import SimpleNamespace
        from tools.open_door import memory_example
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        for count, pages in ((8, False), (9, True), (256, True), (513, True)):
            src = f"memory (a : roArray U64 @ x0 length {count}) returns U64 @ x0"
            writer = memory.Writer("f", memory.read(src), src, "R")
            writer.text()
            ex = memory_example.write(writer, fn, {})
            self.assertEqual("mapping.outputPagesOK" in ex, pages, count)
            self.assertEqual("Mapping.output_of_pages" in ex, pages, count)
            self.assertEqual("import CertiFFI.Card.Entry.CallSafety.PlatformPages\n" in ex, pages, count)
            self.assertIn(f"theorem window : mapping.outputOK 4294967296 {8 * count} = true", ex)

    def test_example_says_that_no_element_is_missing(self):
        # Lean 4.35 finds out by itself that `match i, small with` has all cases up to 15 of them, not from 16 on.
        from types import SimpleNamespace
        from tools.open_door import memory_example
        fn = SimpleNamespace(pc=0x10000000, words=[0xd65f03c0])
        for count in (1, 15, 16, 60):
            src = f"memory (a : roArray U64 @ x0 length {count}) returns U64 @ x0"
            writer = memory.Writer("f", memory.read(src), src, "R")
            writer.text()
            ex = memory_example.write(writer, fn, {})
            self.assertIn(f"    | {count - 1}, _ => exact a_{count - 1}\n", ex)
            self.assertEqual(f"\n    | more + {count}, no => exact absurd no (by omega)\n" in ex, count > 15, count)

    def test_out_array_refusals(self):
        # outArray ... or null refused.
        self.refused("memory (a : outArray U64 @ x0 length 2 or null) returns void", "outArray ... or null", "not supported")
        # outArray with length 0 refused.
        self.refused("memory (a : outArray U64 @ x0 length 0) returns void", "a length of 0 elements")
        # outArray in requires refused, while a struct field sharing the name still passes.
        self.refused("memory (a : outArray U64 @ x0 length 2) returns void requires m.a.length = 2",
                     "outArray", "no initial value")
        box = "struct Box size 8 align 8 [a : U64 @ 0]\n"
        self.assertIn("def allowed", text(box + "memory (b : roStruct Box @ x0) (a : outArray U64 @ x1 length 2) returns void requires m.b.a = 0"))
        # outArray with assumes refused.
        self.refused("memory (a : outArray U64 @ x0 length 2) returns void stack 32 assumes third",
                     "an outArray together with `assumes` is not supported yet")
        # outArray in an assumed function refused.
        with self.assertRaises(SystemExit) as stop:
            memory.assumable("f", memory.read("memory (a : outArray U64 @ x0 length 2) returns void"))
        self.assertIn("assumed function that gets an array is not supported yet", str(stop.exception))

    def test_out_array_computed_and_null_refusals(self):
        # C int (32-bit or signed) or scaled register length for an outArray is refused.
        for ty in ("I32", "U32", "I64"):
            with self.subTest(ty=ty):
                self.refused(f"memory (a : outArray U64 @ x0 length n) (n : {ty} @ x1) returns void",
                             "outArray", "C int or scaled register length", "not supported yet")
        self.refused("memory (a : outArray U64 @ x0 length 2 * n) (n : U64 @ x1) returns void",
                     "outArray", "C int or scaled register length", "not supported yet")
        # Signed or scaled struct-field length for an outArray is refused.
        sbox = "struct SBox size 8 align 4 [n : I32 @ 0, u : U32 @ 4]\n"
        self.refused(sbox + "memory (b : roStruct SBox @ x0) (a : outArray U64 @ x1 length b.n) returns void",
                     "outArray", "signed or scaled length", "not supported yet")
        self.refused(sbox + "memory (b : roStruct SBox @ x0) (a : outArray U64 @ x1 length 2 * b.u) returns void",
                     "outArray", "signed or scaled length", "not supported yet")
        # outArray behind a struct that may be NULL is refused.
        self.refused(LOG + "memory (l : roStruct Log @ x0 or null) (d : outArray U64 @ l.buf length l.cap) returns void",
                     "outArray behind l, which may be NULL, is not supported yet")


    def test_memory_items_import_and_compared(self):
        # MemoryItems is imported only when a way marks uses_items, and compared allows it only when arrays are declared.
        arr_src = "memory (a : roArray U64 @ x0 length n) (n : I32 @ x1) returns U64 @ x0"
        struct_src = COUNT + "memory (c : roStruct Count @ x0) returns U32 @ x0"
        def ways_flag(items):
            def w(writer):
                writer.uses_items = items
                return ""
            w.rows = w.jumps = w.amounts = False
            return w
        plain = memory.Writer("f", memory.read(arr_src), arr_src, memory.RULES).text(ways_flag(False))
        self.assertNotIn("MemoryItems", plain)
        memory.compared("f", plain)
        shifted = memory.Writer("f", memory.read(arr_src), arr_src, memory.RULES).text(ways_flag(True))
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryItems", shifted)
        memory.compared("f", shifted)
        no_arr = memory.Writer("f", memory.read(struct_src), struct_src, memory.RULES).text(ways_flag(True))
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.MemoryItems", no_arr)
        with self.assertRaises(SystemExit):
            memory.compared("f", no_arr)

    def test_signed_claim_and_refusals(self):
        out = text(COUNT + "memory (c : rwStruct Count @ x0) returns void signed")
        self.assertIn("WorksSigned code [] blocks", out)
        self.assertIn("Claim.CanSign s", out)
        self.refused(COUNT + "memory (c : rwStruct Count @ x0) returns void stack 16 assumes g signed", "not supported yet")
        self.refused("memory (pos : U64 @ x0) returns U32 @ x0 constants t : U32 length 4 signed", "not supported yet")
        ring = ("struct Ring size 24 align 8 [buf : U64 @ 0, next : U64 @ 8, cap : U64 @ 16]\n"
                "memory (r : {}Struct Ring @ x0) (d : roArray U64 @ r.buf length r.cap) returns void position r.next in d")
        for word in (" signed", " anywhere", " signed anywhere"):
            self.refused(ring.format("rw") + word, "a field that the function may write (r.next)")
            memory.read(ring.format("ro") + word)
        memory.read(ring.format("rw"))

if __name__ == "__main__":
    unittest.main()
