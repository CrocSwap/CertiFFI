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
                text(mem.read_text(encoding="utf-8"))           # must not raise

    def test_a_pointer_behind_one_that_may_be_null_is_refused(self):
        self.refused(LOG + "memory (l : rwStruct Log @ x0 or null) (d : rwArray U64 @ l.buf length l.cap) returns void", "may be NULL", "not supported")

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

    def test_the_library_holds_the_helper_theorems_that_lean_would_write(self):
        """Lean writes a helper theorem of the library into the first file that needs it. In two Memory.lean files it would be declared twice."""
        rules = (check.ROOT / "CertiFFI/Card/Entry/CallSafety/MemoryValues.lean").read_text(encoding="utf-8")
        for name in ("blockObj.congr_simp", "blockObj.eq_1", "maybeObj.congr_simp", "maybeObj.eq_1", "maybeObj.eq_2"):
            self.assertRegex(rules, rf"(?m)^(?!.*`{re.escape(name)}`).*\b{re.escape(name)}\b", name)

    def test_names_that_lean_reads_itself(self):
        out = text(LOG.replace("next", "end") + COUNT.replace("last", "at") + PUT.replace("l.next", "l.end"))
        for piece in ("  «end» : Nat", "  «at» : BitVec 32", "{ m.l with «end» := k }", "r.l.«end» ≤ r.d.length", "theorem load_l_end "):
            self.assertIn(piece, out)
        self.assertIsNone(re.search(r"\w«", out))                                  # not p_l_«end»: Lean reads that as two names
        self.assertIsNone(re.search(r"\.(end|at)\b", out[out.index("-/"):]))      # behind the head, which repeats the description
        self.refused(LOG.replace("struct Log", "struct State") + COUNT + PUT.replace("rwStruct Log", "rwStruct State"), "struct State", "another name")

    def test_a_length_with_a_sign_is_refused(self):
        self.refused(LOG.replace("cap : U32", "cap : I32") + COUNT + PUT, "number with a sign", "-1 would be read as the largest number of its size")
        one = "memory (d : rwArray U64 @ x0 length n) (n : I64 @ x1) returns void"
        self.refused(one, "number with a sign")
        text(one.replace("I64", "U64"))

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
        for more in ("stack 16 calls g", "stack 16 assumes g"):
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

    def test_vector_registers_are_refused_with_the_program(self):
        """ldp q0, q1, [x1]; stp q0, q1, [x0]; ret. Before, this ended in a traceback."""
        with tempfile.TemporaryDirectory() as folder:
            folder = pathlib.Path(folder)
            (folder / "m").write_text(LOG + "memory (l : rwStruct Log @ x0) returns void")
            (folder / "elf").write_bytes(laid({"f": (0xAD400420, 0xAD000400, RET), "g": (RET,)}))
            for function, more, status in (("f", (), 1), ("f", ("--example",), 1), ("g", (), 0), ("g", ("--example",), 0)):
                (folder / "out/OpenDoor").mkdir(parents=True, exist_ok=True)
                done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.memory", "--elf", str(folder / "elf"), "--function", function,
                                       "--memory", str(folder / "m"), "--out", str(folder / "out"), *more],
                                      cwd=pathlib.Path(__file__).resolve().parents[2], text=True, capture_output=True)
                self.assertEqual("uses vector registers, first at instruction 0" in done.stderr, bool(status), done.stderr)
                self.assertNotIn("Traceback", done.stderr)
                self.assertEqual(done.returncode, status, done.stderr)
                self.assertEqual((folder / "out/OpenDoor" / function / "Memory.lean").exists(), not status)
                if not status:                                       # `check` refuses `theorem result : Claim model`
                    self.assertIn("theorem result : Works code [] blocks", done.stdout)


if __name__ == "__main__":
    unittest.main()
