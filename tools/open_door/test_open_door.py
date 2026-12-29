# SPDX-License-Identifier: Apache-2.0
"""Tests without Lean. They do not show that Lean accepts a written text or that `index build` works.
After a change of `listing.lean` or index.lean, compile one written text and run `index build`."""
import contextlib
import io
import json
from pathlib import Path
import re
import shlex
import struct
import tempfile
import unittest
from unittest import mock

from ..walk_gen.safety.loader import PAGE_SIZES
from . import index, listing, paths

ROOT = Path(__file__).resolve().parents[2]
ADD, RET, NOP = 0x8B010000, 0xD65F03C0, 0xD503201F       # add x0, x0, x1; ret; nop
PC = 0x80000000                                          # No pinned program lies there.
PAGE = PAGE_SIZES[-1]


def program(functions):
    """A static program file with these functions, one after another."""
    code = b"".join(struct.pack(f"<{len(w)}I", *w) for w in functions.values())
    names, symbols, at = b"\0", struct.pack("<IBBHQQ", 0, 0, 0, 0, 0, 0), PC
    for name, words in functions.items():
        symbols += struct.pack("<IBBHQQ", len(names), 0x12, 0, 1, at, 4 * len(words))
        names, at = names + name.encode() + b"\0", at + 4 * len(words)
    text = PAGE
    sym, strings = text + len(code), text + len(code) + len(symbols)
    sections = strings + len(names)
    head = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
        "<HHIQQQIHHHHHH", 2, 183, 1, PC, 64, sections, 0, 64, 56, 1, 64, 4, 3)
    load = struct.pack("<IIQQQQQQ", 1, 5, text, PC, PC, len(code), len(code), PAGE)
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    table = (row(*[0] * 10) + row(0, 1, 6, PC, text, len(code), 0, 0, 4, 0) +
             row(0, 2, 0, 0, sym, len(symbols), 3, 1, 8, 24) + row(0, 3, 0, 0, strings, len(names), 0, 0, 1, 0))
    return (head + load).ljust(text, b"\0") + code + symbols + names + table


class OpenDoorTests(unittest.TestCase):
    def describe(self, *words, name="f", others=None):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "p.elf"
            path.write_bytes(program({name: words} | (others or {})))
            return listing.describe(path, name)

    def forms(self, *words, **rest):
        report, _ = self.describe(*words, **rest)
        return {x["form"].rsplit(".", 1)[1]: x["fits"] for x in report["forms"]}

    def possible(self, *words, **rest):
        return {name for name, fits in self.forms(*words, **rest).items() if fits == "possible"}

    def test_branch_protection_is_named(self):
        report, _ = self.describe(0xD503245F, 0xD503235F, RET)
        said = [x["why"] for x in report["gaps"]]
        self.assertTrue(said[0].startswith("this is bti c, which the compiler adds for branch protection. The tool gives no pass"))
        self.assertTrue(said[1].startswith("the library has no name for this instruction"))

    def test_every_claim_text_of_the_library_is_judged(self):
        folder = ROOT / "CertiFFI/Card/Entry/CallSafety"
        found = set()
        for file in ("Claim.lean", "StructClaim.lean"):
            for name, head in re.findall(r"^def (\S+)((?:(?!:=|\n\n).)*):=", (folder / file).read_text(), re.M | re.S):
                if re.search(r"\(f : Code\)", head) and head.rstrip().endswith("Prop"):
                    found.add(name)
        found -= {"Called", "ReadsBlocks.Satisfiable"}  # Parts of a claim, not one.
        self.assertIn("structure Certified (f : Code)", (folder / "Works.lean").read_text(encoding="utf-8"))
        self.assertEqual(found | {"Works"}, set(self.forms(ADD, RET)))

    def test_branch_protection_with_a_step(self):
        """The step alone must not make a function look possible that every certify line refuses."""
        signed = (0xD503233F, 0xA9BF7BFD, 0xA8C17BFD, 0xD50323BF, RET)   # paciasp; stp; ldp; autiasp; ret
        for words, at in ((signed, [0, 3]), ((0xD503245F, ADD, RET), [0])):
            report, text = self.describe(*words)
            self.assertEqual(at, [x["index"] for x in report["gaps"]])
            for gap in report["gaps"]:
                self.assertEqual("step", gap["blocks"])
                self.assertIn("The tool gives no pass for a function with it", gap["why"])
            self.assertIsNotNone(text)                                # A proof by hand can still use the listing.
        self.assertEqual({"no"}, set(self.forms(*signed).values()))
        self.assertIn('no place for the conditions in docs/MATRIX.md, "Branch protection"', self.verdict("Frame", *signed)[1])
        self.assertEqual({"Scalar", "Exact"}, self.possible(0xD503245F, ADD, RET))

    def test_numbers_only(self):
        self.assertEqual({"Scalar", "Exact"}, self.possible(ADD, RET))
        self.assertEqual("weaker", self.forms(ADD, RET)["Frame"])

    def test_one_load(self):                                        # ldr x0, [x0, #8]
        got = self.possible(0xF9400400, RET)
        self.assertEqual({"Tables", "ReadsBlocks", "Works"}, got)            # An array may be empty, but this always reads.

    def verdict(self, form, *words, **rest):
        report, _ = self.describe(*words, **rest)
        return next((x["fits"], " ".join(x["why"] + x["must_check"])) for x in report["forms"] if x["form"].endswith("." + form))

    def test_store_of_an_argument_must_not_change_the_new_contents(self):    # str x1, [x0, #8]
        self.assertEqual({"InPlace", "Works"}, self.possible(0xF9000401, RET))
        self.assertIn("Nothing of another argument may be left in what instruction 0 stores", self.verdict("InPlace", 0xF9000401, RET)[1])
        # ldr w2, [x0]; bfi x1, x2, #0, #32; str w1, [x0]; ret: x1 is only in bits that are not stored.
        self.assertEqual("possible", self.verdict("InPlace", 0xB9400002, 0xB3407C41, 0xB9000001, RET)[0])

    def test_works_takes_followed_pointers_and_paths_without_a_return(self):
        followed = 0xF9400001, 0xF9400020, RET                       # ldr x1, [x0]; ldr x0, [x1]; ret
        self.assertEqual({"Works"}, self.possible(*followed))
        self.assertIn("(place .stored): instruction 1 uses one", self.verdict("Works", *followed)[1])
        self.assertNotIn(".stored", self.verdict("Works", 0xF9400400, RET)[1])
        self.assertEqual("weaker", self.verdict("Works", ADD, RET)[0])
        # adrp x1, the next page; ldr x0, [x1]; ret
        self.assertEqual("no", self.verdict("Works", 0xB0000001, 0xF9400020, RET)[0])
        # adrp x1, the next page; ldr x0, [x1, x0, lsl #3]; ret: a table of the program file, the index is an argument
        fits, why = self.verdict("Works", 0xB0000001, 0xF8607820, RET)
        self.assertEqual("no", fits)
        self.assertIn("instruction 1 uses a place in the program file", why)
        self.assertEqual("no", self.verdict("Works", 0xB0000001, 0x8B000021, 0xF9400020, RET)[0])   # the same with add x1, x1, x0
        # ldr x1, [sp, #8]; ldr x0, [x1]; ret
        self.assertIn("keeps an address on its stack", self.verdict("Works", 0xF94007E1, 0xF9400020, RET)[1])
        self.assertEqual("no", self.verdict("Works", 0xF9400120, RET)[0])        # ldr x0, [x9]
        self.assertIn("only fills", self.verdict("Works", 0xF900011F, RET)[1])   # str xzr, [x8]
        self.assertEqual("no", self.verdict("Works", 0x14000000)[0])             # b to itself: no return
        # cbz x0, 2; ret; bl to another function, which never returns
        fits, why = self.verdict("Works", 0xB4000040, RET, 0x94000001, others={"g": (RET,)})
        self.assertEqual("possible", fits)
        self.assertIn("shuts out the path that runs past the end", why)

    def test_an_index_does_not_make_a_place_in_the_program_file_an_argument(self):
        table = 0xB0000001, 0xF8607820, RET                          # adrp x1; ldr x0, [x1, x0, lsl #3]; ret
        added = 0xB0000001, 0x8B000021, 0xF9400020, RET              # adrp x1; add x1, x1, x0; ldr x0, [x1]; ret
        for words in (table, added):
            self.assertEqual(set(), self.possible(*words))
            for form in ("Tables", "ReadsBlocks"):
                self.assertIn("starts from a place in the program file", self.verdict(form, *words)[1])
        # ldr x0, [x0, x1, lsl #3]; ret: two arguments
        self.assertLessEqual({"Tables", "ReadsBlocks", "Works"}, self.possible(0xF8617800, RET))
        # ldr x2, [x0]; ldr x0, [x1, x2, lsl #3]; ret: the index comes from memory
        nested = 0xF9400002, 0xF8627820, RET
        self.assertLessEqual({"Tables", "Works"}, self.possible(*nested))
        self.assertIn("only the index, not the pointer: instruction 1 uses it", self.verdict("Tables", *nested)[1])
        self.assertNotIn("only the index", self.verdict("Tables", 0xF8617800, RET)[1])
        # ldr x1, [x0]; ldr x0, [x1, x2, lsl #3]; ret: p->data[i], and only Works can say it
        behind = 0xF9400001, 0xF8627820, RET
        self.assertEqual("possible", self.verdict("Works", *behind)[0])
        self.assertNotIn("only the index", self.verdict("Works", *behind)[1])
        self.assertIn("only the index", self.verdict("Tables", *behind)[1])

    def test_every_origin_of_an_address_alone_and_beside_an_argument(self):
        # x19 is argument x1, and x9 the value of the given origin. Then a load or a store at x9, or at x9 + 8 * x19.
        keep = 0xAA0103F3                                            # mov x19, x1
        origins = {"program": (0xB0000009,),                         # adrp x9
                   "memory": (0xF9400269,),                          # ldr x9, [x19]
                   "call": (0x94000004, 0xAA0003E9),                 # bl g; mov x9, x0
                   "argument": (0xAA0203E9,)}                        # mov x9, x2
        loads = {"alone": 0xF9400120, "beside": 0xF8737920}          # ldr x0, ...
        stores = {"alone": 0xF900013F, "beside": 0xF833793F}         # str xzr, ...
        # (does the older text fit, does it ask for the index), then the same for Works
        expected = {("program", "alone"): ("no", "no", ""), ("program", "beside"): ("no", "no", ""),
                    ("memory", "alone"): ("no", "possible", "place .stored"), ("memory", "beside"): ("possible", "possible", "place .stored"),
                    ("call", "alone"): ("no", "no", ""), ("call", "beside"): ("no", "possible", "the result of a call is only the index"),
                    ("argument", "alone"): ("possible", "possible", ""), ("argument", "beside"): ("possible", "possible", "")}
        for older, accesses in (("Tables", loads), ("InPlace", stores)):
            for (origin, how), (old, works, words) in expected.items():
                with self.subTest(older, origin=origin, how=how):
                    code = (keep, *origins[origin], accesses[how], RET)
                    others = {"g": (RET,)} if origin == "call" else None
                    if origin == "call":                             # `bl` counts from its own place to the end of f.
                        code = (keep, 0x94000000 | len(code) - 1, *code[2:])
                    report, _ = self.describe(*code, others=others)
                    found = {x["form"].rsplit(".", 1)[1]: x for x in report["forms"]}
                    self.assertEqual((old, works), (found[older]["fits"], found["Works"]["fits"]))
                    text = " ".join(found["Works"]["must_check"])
                    self.assertIn(words, text)
                    self.assertEqual(origin == "call" and works == "possible", "only the index" in text)
                    self.assertEqual((origin, how) == ("memory", "beside"), "only the index" in " ".join(found[older]["must_check"]))

    def test_a_call_may_give_the_index_but_not_the_pointer(self):
        # bl g; ldr x0, [x19, x0, lsl #3]; ret, and without x19. x19 is no argument, so x1 is first moved there.
        index = 0xAA0103F3, 0x94000003, 0xF8607A60, RET              # mov x19, x1; bl g; ldr x0, [x19, x0, lsl #3]; ret
        fits, why = self.verdict("Works", *index, others={"g": (RET,)})
        self.assertEqual("possible", fits)
        self.assertIn("only the index", why)
        self.assertEqual("no", self.verdict("Works", 0x94000003, 0xF9400000, RET, others={"g": (RET,)})[0])

    def test_the_end_address_is_no_second_array(self):
        # cmp x0, x1; b.eq 5; ldr x2, [x0]; ldur x3, [x1, #-8]; add x0, x2, x3; ret
        both = 0xEB01001F, 0x54000080, 0xF9400002, 0xF85F8023, 0x8B030040, RET
        self.assertEqual("possible", self.verdict("Array", *both)[0])
        self.assertIn("end address", self.verdict("Array", *both)[1])
        self.assertEqual("no", self.verdict("ArrayLoop", *both)[0])          # These texts have no `ends`.
        self.assertEqual("no", self.verdict("Records", *both)[0])
        # cbz x3, 4; ldr x4, [x0]; ldr x5, [x1]; ldr x6, [x2]; ret
        three = 0xB4000083, 0xF9400004, 0xF9400025, 0xF9400046, RET
        self.assertEqual("no", self.verdict("Array", *three)[0])
        # cmp x0, x1; b.eq 4; str xzr, [x0]; stur xzr, [x1, #-8]; ret
        stores = 0xEB01001F, 0x54000060, 0xF900001F, 0xF81F803F, RET
        for form, fits in dict(Writes="possible", Updates="possible", Overlap="no", InPlace="no").items():
            self.assertEqual(fits, self.verdict(form, *stores)[0], form)

    def test_search_reads_through_the_end_address_only(self):
        # cmp x0, x1; b.eq 3; ldur x3, [x1, #-8]; ret: x0 comes back as it was.
        fits, why = self.verdict("Search", 0xEB01001F, 0x54000040, 0xF85F8023, RET)
        self.assertEqual("possible", fits)
        self.assertIn("one of these must hold the pointer or the end address", why)      # Here x0 is the pointer.

    def test_a_second_array_that_is_never_read_is_no_mistake(self):
        words = 0xB4000042, 0xF9400000, RET                          # cbz x2, 2; ldr x0, [x0]; ret
        for form in ("TwoArrays", "SearchTwo", "Overlap"):
            self.assertNotIn("two pointers", self.verdict(form, *words)[1])
        self.assertEqual(("weaker", "all addresses come from one argument, and Array says the same without a second array"),
                         self.verdict("TwoArrays", *words))
        self.assertEqual("weaker", self.verdict("SearchTwo", *words)[0])
        self.assertEqual("weaker", self.verdict("Overlap", 0xB4000042, 0xB900001F, RET)[0])  # ... str wzr, [x0]

    def test_a_loaded_address_is_no_different_argument(self):
        # cbz x1, 4; ldr x2, [x0]; ldr x3, [x2]; ldr x4, [x1]; ret
        for form in ("ArrayLoop", "Records"):
            why = self.verdict(form, 0xB4000081, 0xF9400002, 0xF9400043, 0xF9400024, RET)[1]
            self.assertIn("instructions 1 and 3 read through different arguments", why)
        # cbz x1, 3; ldr x2, [x0]; ldr x3, [x2]; ret
        fits, why = self.verdict("Records", 0xB4000061, 0xF9400002, 0xF9400043, RET)
        self.assertEqual("no", fits)
        self.assertNotIn("different arguments", why)

    def test_the_json_calls_a_condition_a_condition(self):
        for words in ((ADD, RET), (0xF9400400, RET), (0xF9000401, RET), (0xEB01001F, 0x54000040, 0xF85F8023, RET)):
            for x in self.describe(*words)[0]["forms"]:
                self.assertEqual(x["fits"] != "possible", bool(x["why"]), x)
                self.assertTrue(x["fits"] == "possible" or not x["must_check"], x)

    def test_a_barrier_is_no_processor_setting(self):                # sb; ret
        report, _ = self.describe(0xD50330FF, RET)
        self.assertEqual(["no claim text here allows a system instruction (a processor setting or a barrier)"],
                         [gap["why"] for gap in report["gaps"]])

    def test_a_fixed_number_of_steps_is_a_condition(self):
        # ldr x2, [x0]; cbz x2, 3; nop; ret
        self.assertIn("every call takes the same number of steps, although the paths have from 3 to 4",
                      self.verdict("Tables", 0xF9400002, 0xB4000042, NOP, RET)[1])

    def test_a_branch_at_the_end_runs_past_it(self):
        report, _ = self.describe(0xD2800000, 0xB4FFFFE0)            # mov x0, #0; cbz x0, 0
        self.assertEqual([], report["calls"])
        self.assertIn("runs past the end", self.verdict("Scalar", 0xD2800000, 0xB4FFFFE0)[1])
        report, _ = self.describe(ADD, 0x14000001, others={"g": (RET,)})      # add; b g
        self.assertEqual([True], [call["tail"] for call in report["calls"]])

    def test_a_called_function_may_change_x18(self):
        report, _ = self.describe(0x94000002, RET, others={"g": (RET,)})
        self.assertIn("x18", report["instructions"][0]["writes"])
        self.assertNotIn("x19", report["instructions"][0]["writes"])

    def test_a_loaded_pointer_has_only_works(self):                # ldr x0, [x0]; ldr x0, [x0]
        self.assertEqual({"Works"}, self.possible(0xF9400000, 0xF9400000, RET))

    def test_loop_over_an_array(self):
        # cbz x1, 6; ldrb w3, [x0], #1; add x2, x2, x3; subs x1, x1, #1; b.ne 1; mov x0, x2; ret
        words = 0xB40000C1, 0x38401403, 0x8B030042, 0xF1000421, 0x54FFFFA1, 0xAA0203E0, RET
        report, text = self.describe(*words)
        self.assertEqual({"from": 4, "to": 1}, report["loop"])
        self.assertEqual({"shortest": 2, "longest": None, "without_called_functions": False}, report["steps"])
        self.assertLessEqual({"Array", "ArrayLoop"}, self.possible(*words))
        self.assertIn("count := 7", text)

    def test_stack_and_call(self):
        # stp x29, x30, [sp, #-16]!; bl g; ldp x29, x30, [sp], #16; ret
        words = 0xA9BF7BFD, 0x94000003, 0xA8C17BFD, RET
        report, text = self.describe(*words, others={"g": (ADD, RET)})
        self.assertEqual({"Calls"}, self.possible(*words, others={"g": (ADD, RET)}))
        self.assertEqual([dict(index=1, address=PC + 16, names=["g"], tail=False)], report["calls"])
        self.assertIn("if i = 0 then 16 else if i = 2 then 8 else 1", text)
        self.assertEqual(["sp"], report["accesses"][0]["address_from"])

    def test_steps_after_sub_sp_are_stated_for_any_state(self):
        def parts(*words, cuts=()):
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "p.elf"
                path.write_bytes(program({"f": words}))
                text = paths.write(path, "f", list(cuts), folder)[1].read_text()
            return re.findall(r"  have part(\d+) \(a : StateSnap\)", text)
        down, up = 0xD10043FF, 0x910043FF                          # sub sp, sp, #16; add sp, sp, #16
        # mov x1, #1; add x2, sp, #8; nop; ldr x0, [x2]; add x0, x0, x1. No store through SP. Without `part` Lean ends with
        # "maximum recursion depth" at mov.
        self.assertEqual(list("0123456"), parts(down, 0xD2800021, 0x910023E2, NOP, 0xF9400040, ADD, up, RET))
        # mov x1, #1; cut: add x0, x0, x1; subs x2, x2, #1; b.ne cut. A loop: the ways 0 1, 2 3 4 and 2 3 4 5.
        self.assertEqual(list("012342345"), parts(down, 0xD2800021, ADD, 0xF1000442, 0x54FFFFC1, up, RET, cuts=[2]))
        # A load or store can move SP, too. str x19, [sp, #-16]! or stp x29, x30, [sp, #-16]!, the same loop, then ldr or ldp.
        for save, restore in ((0xF81F0FF3, 0xF84107F3), (0xA9BF7BFD, 0xA8C17BFD)):
            self.assertEqual(list("012342345"), parts(save, 0xD2800021, ADD, 0xF1000442, 0x54FFFFC1, restore, RET, cuts=[2]))
        self.assertEqual(list("012"), parts(0xF84107E1, ADD, NOP, RET))    # ldr x1, [sp], #16
        # SP stays: the text is as before. The second one is add x2, sp, #8; add x0, x0, x1.
        self.assertEqual([], parts(ADD, NOP, ADD, RET))
        self.assertEqual([], parts(0x910023E2, ADD, RET))

    def test_stores_with_a_negative_offset(self):
        """Lean's kernel ran out of 8 GB on them. So each is proved for a variable address, and all steps for any state."""
        def counts(*words):
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "p.elf"
                path.write_bytes(program({"f": words}))
                text = paths.write(path, "f", [], folder)[1].read_text()
            return len(re.findall(r"have part\d+ \(a : StateSnap\)", text)), len(re.findall(r"have store\d+ \(B : BitVec 64\)", text))
        # stur w1, [x0, #-4]; sturh and sturb w1, [x0, #-2]; stp x1, x2, [x0, #-16]. Then add x0, x0, x1.
        for word in (0xB81FC001, 0x781FE001, 0x381FE001, 0xA93F0801):
            self.assertEqual((2, 1), counts(word, ADD, RET))
        # str w1, [x0, #4]; stp x1, x2, [x0, #16]; str w1, [x0], #-4; ldur w1, [x0, #-4]: as before.
        for word in (0xB9000401, 0xA9010801, 0xB81FC401, 0xB85FC001):
            self.assertEqual((0, 0), counts(word, ADD, RET))

    def test_stores_of_the_zero_register(self):
        def text(*words):
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "p.elf"
                path.write_bytes(program({"f": words}))
                return paths.write(path, "f", [], folder)[1].read_text()
        # strb wzr, [x0, x1]; strb wzr, [x0, w1, sxtw]; strb wzr, [x0, w1, uxtw]: the rule for extended indices, also for the plain one.
        for word, option in ((0x3821681F, 3), (0x3821C81F, 6), (0x3821481F, 2)):
            with self.subTest(hex(word)):
                out = text(word, RET)
                self.assertIn("stepStrbRegExtTimed", out)
                self.assertIn(f"(ix := some (.extended 1 {option} 0)) (wr := true)", out)
        # strb w2, [x0, x1]: as before. strb wzr, [x0, xzr]: the library has no rule for this index.
        self.assertIn("stepStrbRegTimed", text(0x38216802, RET))
        with self.assertRaisesRegex(ValueError, "needs a GPR and a valid extension"):
            text(0x383F681F, RET)
        # stur xzr, [x0, #-8]; stur wzr, [x0, #-4]; stur xzr, [sp, #-16]
        for word in (0xF81F801F, 0xB81FC01F, 0xF81F03FF):
            self.assertIn("stepSturTimed", text(word, RET))
        # At SP every address with this offset is no multiple of the size, so nobody could give the premise.
        for word, words in ((0xF80223FF, r"stur of 8 bytes at sp \+ 34: this address is no multiple of 8\. The chip allows that"), (0xF81FC3E1, r"stur of 8 bytes at sp - 4: "),
                            (0xF84023E1, r"ldur of 8 bytes at sp \+ 2: ")):
            with self.assertRaisesRegex(ValueError, words):
                text(word, RET)
        # ldrb wzr, [x0, x1] stays refused.
        with self.assertRaisesRegex(ValueError, "ordinary base and data register"):
            text(0x3861681F, RET)

    def test_branches_keep_flags_that_are_read_behind_them(self):
        def text(*words, cuts=()):
            with tempfile.TemporaryDirectory() as folder:
                path = Path(folder) / "p.elf"
                path.write_bytes(program({"f": words}))
                return paths.write(path, "f", list(cuts), folder)[1].read_text()
        # cmp x0, x1; BRANCH to the last two; mov x0, x3; ret; csel x0, x0, x1, lt; ret
        cmp, rest = 0xEB01001F, (0xAA0303E0, RET, 0x9A81B000, RET)
        for rule, word in (("Cbnz", 0xB5000062), ("Cbz", 0xB4000062), ("Tbz", 0x36180062), ("Tbnz", 0x37180062)):
            with self.subTest(rule):
                kept = text(cmp, word, *rest)
                self.assertIn(f"KeepFlags.step{rule}Timed", kept)
                self.assertIn("public import CertiFFI.Card.Walk.BranchFlags\n", kept)
                self.assertIn("abbrev checkedWords : List Nat := [0, 1, 2, 4]", kept)
                # `none` stays only in the state at the entry, which knows nothing about the flags. No way asks for a proof about them.
                self.assertNotIn("fl := none", kept)
                self.assertNotIn("(flags", kept)
                # A comparison behind the branch, or no reader: the text is as before.
                for plain in (text(word, *rest[:2], cmp, *rest[2:]), text(cmp, word, *rest[:2], ADD, RET)):
                    self.assertNotIn("BranchFlags", plain)
                    self.assertNotIn("KeepFlags", plain)
        # A cut between the branch and csel changes nothing: the state at the cut has the flags.
        self.assertIn("KeepFlags.stepCbnzTimed", text(cmp, 0xB5000062, *rest, cuts=[4]))
        # b to the next instruction, or stp x29, x30, [sp, #-16]!, before csel. Their rules forget the flags, so the tool stops.
        for word in (0x14000001, 0xA9BF7BFD):
            with self.assertRaisesRegex(SystemExit, r"instruction 2 \(csel\) reads flags that were set before instruction 1 "):
                text(cmp, word, 0x9A81B000, RET)

    def test_registers_and_data(self):
        report, _ = self.describe(0xF9400400, RET)
        first = report["instructions"][0]
        self.assertEqual((["x0"], ["x0"]), (first["reads"], first["writes"]))
        self.assertEqual(dict(store=False, base="x0", offset=8, index=None, bytes=8, element=8, registers=["x0"],
                              base_moves_by=None), first["data"])

    def test_listing_says_at_once_what_paths_refuses(self):
        # ldr xzr, [x0, #8]; ldr x2, [x0, xzr]; ldp x2, xzr, [x0]; cbz x0, the next instruction
        for word in (0xF940041F, 0xF87F6802, 0xA9407C02, 0xB4000020):
            report, text = self.describe(word, RET)
            self.assertEqual([(0, "paths")], [(gap["index"], gap["blocks"]) for gap in report["gaps"]], hex(word))
            self.assertIsNotNone(text)                               # A proof by hand is still possible.
        # ldr x2, [x0, #8]; ldr x2, [sp, #8]; str xzr, [x0, #8]; ldr x2, [x0, w1, uxtw #3]; str x2, [x0, #8]!
        for word in (0xF9400402, 0xF94007E2, 0xF900041F, 0xF8615802, 0xF8008C02):
            self.assertEqual([], self.describe(word, RET)[0]["gaps"], hex(word))

    def test_unknown_instruction_gives_no_lean_text(self):          # udf #0
        report, text = self.describe(0, RET)
        self.assertIsNone(text)
        self.assertEqual([0], [gap["index"] for gap in report["gaps"]])
        self.assertEqual([], report["forms"])

    def test_files_lie_where_lean_looks_and_no_old_text_stays(self):
        with tempfile.TemporaryDirectory() as folder:
            elf, out = Path(folder) / "p.elf", Path(folder) / "out"
            for words, code, files in (((ADD, RET), 0, ["f.json", "f.lean"]), ((0, RET), 1, ["f.json"])):
                elf.write_bytes(program({"f": words}))
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(code, listing.main(["--elf", str(elf), "--function", "f", "--out", str(out)]))
                self.assertEqual(files, sorted(x.name for x in (out / "OpenDoor").iterdir()))

    def test_the_printed_words(self):
        def said(*words, function="f"):
            with tempfile.TemporaryDirectory() as folder:
                elf = Path(folder) / "p.elf"
                elf.write_bytes(program({"f": words}))
                with contextlib.redirect_stdout(io.StringIO()) as out, contextlib.redirect_stderr(io.StringIO()) as err:
                    code = listing.main(["--elf", str(elf), "--function", function, "--out", folder])
                return code, out.getvalue().replace(folder, "DIR"), err.getvalue()
        code, out, _ = said(0xF9400400, RET)                         # ldr x0, [x0, #8]; ret
        self.assertEqual(0, code)
        self.assertTrue(out.startswith("Reading aid, not a pass. Nothing here is proved.\n"))
        self.assertTrue(out.endswith("Written: DIR/OpenDoor/f.lean and DIR/OpenDoor/f.json\nThis is a reading aid. Nothing is proved.\n"
                                     "Go on: read the definition of each claim text that is possible, and choose one, or write a statement of "
                                     "your own, see chapter 4 of docs/by-hand/README.md. Then let tools/open_door/paths.py write the step "
                                     "proofs, see chapter 5.\n"))
        self.assertNotRegex(said(0x90000000, 0xF9400000, RET)[1], "\n[A-Za-z]+ +(possible|weaker)")      # adrp x0; ldr x0, [x0]; ret
        self.assertTrue(said(0x90000000, 0xF9400000, RET)[1].endswith(
            "\nNone of these claim texts fits, but that is not the end. Go on: write a statement of your own, see chapter 4 of "
            "docs/by-hand/README.md; examples/set_b there has one. Then let tools/open_door/paths.py write the step proofs, see chapter 5.\n"))
        six = " With --callee the check accepts only the nine claims named in chapter 11, not a statement of your own.\n"
        for words, call in (((0x94000002, RET, RET), True), ((0x94000003, 0x90000000, 0xF9400000, RET), True),   # bl first
                            ((ADD, RET), False), ((0x90000000, 0xF9400000, RET), False)):
            self.assertEqual(call, said(*words)[1].endswith("step proofs, see chapter 5." + six), words)
            self.assertEqual(call, "With --callee" in said(*words)[1], words)
        for words in ((0xD50330FF, RET), (0x14000000,), (0xF940041F, RET)):      # sb; ret and a loop without an end and ldr xzr, [x0, #8]
            self.assertTrue(said(*words)[1].endswith("\nThis is a reading aid. Nothing is proved.\n"), words)
        self.assertRegex(out, "\nTables +possible if +each pointer leads to")
        self.assertRegex(out, "\nScalar +no +this text says that the function touches no data, but instruction 0 loads or stores\n")
        self.assertRegex(said(ADD, RET)[1], "\nScalar +possible\n")
        self.assertRegex(said(0xF9400400, 0xF9400000, RET)[1], "but instructions 0 and 1 load or store\n")
        code, out, _ = said(0, RET)
        self.assertEqual(1, code)
        self.assertIn("instruction 0: the library has no name", out)
        self.assertTrue(out.endswith("No Lean text, for the reasons above. Written: DIR/OpenDoor/f.json\n"))
        self.assertEqual((2, "", "ERROR: the program file has no function g\n"), said(ADD, RET, function="g"))

    # The instructions of the finished examples in docs/by-hand/examples.
    EXAMPLES = {
        "total": (0xF9400401, 0xB9400000, 0x9B017C00, RET),
        "pick": (0x92400C00, 0x90000001, 0x9109C021, 0xB8607820, RET),
        "sum_ab": (0xA9400001, 0x8B000020, RET),
        "set_b": (0xF9000401, RET),
        "draw": (0xA9400400, 0xB40000A1, 0x8B000800, 0xF1000421, 0x91000400, 0x54FFFFA1, RET),
        "mark": (0xF9000001, 0xF9000802, RET),
        "read32": (0xB9400000, RET),
        "ahead": (0xA9400400, 0xF9400021, 0x8B000020, RET),
        "touch": (0xA9408402, 0x91000421, 0xF9000801, 0xD2800000, 0xB4000082, 0xF9400040, 0x52800061, 0xB9001441, RET),
        "sum": (0xB9400803, 0x34000143, 0xF9400001, 0xD2800000, 0x8B234823, NOP, 0xB8404422, 0x8B020000, 0xEB03003F, 0x54FFFFA1, RET,
                0xD2800000, RET),
        "one": (0xF81E0FF3, 0x8B010013, 0xF9000FE0, 0xF9400FE0, 0xCB000260, 0xF84207F3, RET),
        "room": (0xD503233F, 0xA9BF7BFD, 0xA8C17BFD, 0xD50323BF, RET),      # paciasp; stp; ldp; autiasp; ret
        "unset": (0xD503233F, 0xA9BF7BFD, 0x910003FD, 0xF9400000, 0xA8C17BFD, 0xD50323BF, 0xB100041F, 0x1A9F17E0, RET)}

    def test_each_finished_example_is_closest_to_itself(self):
        for name, words in self.EXAMPLES.items():
            with self.subTest(name=name):
                rows, _ = listing.rows_of(name, words)
                self.assertEqual(name, paths.closest(rows, (0,) if name == "read32" else ()))
                self.assertTrue((ROOT / "docs/by-hand/examples" / name / "Proof.lean").is_file())
        self.assertEqual("bytesum", paths.closest(listing.rows_of("f", (ADD, RET))[0], (), ["__stack_chk_fail"]))
        self.assertTrue((ROOT / "docs/by-hand/examples/bytesum/Proof.lean").is_file())

    def test_paths_ends_with_the_files_and_the_command_that_checks_them(self):
        with tempfile.TemporaryDirectory(prefix="a b") as folder:    # A space: the command must still be one that can be copied.
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": self.EXAMPLES["draw"], "g": (0xB9400000, RET)}))
            for function, more, same, example in (("f", ["--cut", "2"], [], "draw"),
                                                  ("g", ["--any-address", "0"], ["--any-address", "0"], "read32")):
                argv = ["paths", "--elf", str(elf), "--function", function, "--out", folder, *more]
                with mock.patch("sys.argv", argv), contextlib.redirect_stdout(io.StringIO()) as out:
                    paths.main()
                before, last = out.getvalue().rstrip("\n").split("\n")[-2:]
                self.assertEqual("These are step proofs, not a pass. What the function should do, and the proof of it, are still to be written.", before)
                words, command = last.split(" Then run: ")
                self.assertEqual(f"Go on: write {folder}/OpenDoor/{function}/Proof.lean and Example.lean, see chapters 4 and 6 to 10 of "
                                 f"docs/by-hand/README.md. The closest finished example is in docs/by-hand/examples/{example}.", words)
                self.assertEqual(["python3", "-B", "-m", "tools.open_door.check", "--elf", str(elf), "--function", function, "--dir", folder, *same],
                                 shlex.split(command))
        rows, _ = listing.rows_of("f", (ADD, RET))
        last = paths.go_on(rows, "p.elf", "f", "out", (), ["g", "h"], ["abort"])
        self.assertTrue(last.endswith(" --function f --dir out --callee g --callee h --never abort"))
        self.assertIn("examples/sum_ab. With --callee the check accepts only the nine claims named in chapter 11, not a statement of your own. Then run: ", last)
        self.assertNotIn("the nine claims", paths.go_on(rows, "p.elf", "f", "out", (), (), ["abort"]))
        for more, words in (dict(needs=True), "--joint"), (dict(exits=["stop"]), "--exit stop --joint"), (dict(described=["h"]), "--assumed h --joint"):
            with self.subTest(more=more):
                last = paths.go_on(rows, "p.elf", "f", "out", (), ["g"], **more)
                self.assertTrue(last.endswith(f" --function f --dir out --callee g {words}"), last)
                self.assertNotIn("the nine claims", last)

    def test_a_segment_with_nothing_in_the_file(self):
        """Only variables that start as 0: the linker may give an offset behind the end of the file. With bytes in the file that stays refused."""
        data = program({"f": self.EXAMPLES["draw"]})
        ph, count = struct.unpack_from("<Q", data, 32)[0], struct.unpack_from("<H", data, 56)[0]
        for size, fine in (0, True), (8, False):
            with self.subTest(size=size), tempfile.TemporaryDirectory() as folder:
                more = bytearray(data + data[ph:ph + 56 * count] + struct.pack("<IIQQQQQQ", 1, 6, 0x20000000, 0x90000000, 0x90000000, size, 40, 8))
                struct.pack_into("<Q", more, 32, len(data))
                struct.pack_into("<H", more, 56, count + 1)
                elf = Path(folder) / "p.elf"
                elf.write_bytes(more)
                with mock.patch("sys.argv", ["listing", "--elf", str(elf), "--function", "f", "--out", folder]), \
                        contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as said:
                    try:
                        code = listing.main() or 0
                    except SystemExit as stop:
                        code = stop.code
                self.assertEqual(code in (0, None), fine, said.getvalue())

    def test_which_advice_other_calls_get(self):
        call = lambda *names, tail=False: dict(index=3, address=0x40, names=list(names), tail=tail)
        self.assertEqual(listing.for_calls([]), "")
        self.assertTrue(listing.for_calls([call("g")]).endswith(
            " If you can't prove a called function, see --assumed in chapter 1, or --never if it doesn't come back."))
        self.assertNotIn("see --assumed", listing.for_calls([call("g", tail=True)]))
        self.assertIn(" At instruction 3 it calls 0x40 by a plain branch at its end (a tail call). ", listing.for_calls([call(tail=True)]))

    def test_nothing_found_names_the_parts(self):
        with tempfile.TemporaryDirectory() as folder:
            rows = [dict(name=n, statement="", doc=None, purpose="step", ops=o, conclusion=[c], core=False)
                    for n, o, c in (("a", ["ldp"], "Timed"), ("b", [], "ReadOK"))]
            (Path(folder) / "index.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
            with contextlib.redirect_stderr(io.StringIO()) as said:
                self.assertEqual(1, index.main(["find", folder, "--op", "ldp", "--concludes", "ReadOK"]))
            self.assertIn("Each part alone: --op ldp: 1, --concludes ReadOK: 1", said.getvalue())

    def test_text_depends_on_file_and_function_only(self):
        self.assertEqual(self.describe(ADD, RET), self.describe(ADD, RET))
        self.assertNotIn("/tmp", self.describe(ADD, RET)[1])

    def test_names(self):
        self.assertIn("namespace OpenDoor.«end»", self.describe(ADD, RET, name="end")[1])
        for name in ("a.b", "1f", "f$g"):
            with self.assertRaisesRegex(ValueError, "unsupported identifier"):
                self.describe(ADD, RET, name=name)

    def test_core_names_are_sorted_and_unique(self):
        names = index.core_names()
        self.assertEqual(sorted(set(names)), names)

    def test_a_missing_core_name_is_refused(self):
        with self.assertRaisesRegex(ValueError, "does not have"):
            index.sort("")

    def test_every_instruction_has_a_step_rule_to_look_for(self):
        self.assertEqual(set(index.TABLE), set().union(*index.STEP_RULES.values()))

    def written(self, *words, cuts=()):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": words}))
            with contextlib.redirect_stdout(io.StringIO()):
                paths.write(elf, "f", list(cuts), Path(folder))
            return (Path(folder) / "OpenDoor/f/Paths.lean").read_text()

    def test_a_signed_return_address_gives_named_premises(self):   # paciasp; stp x29, x30, [sp, #-16]!; ldp; autiasp; ret
        text = self.written(0xD503233F, 0xA9BF7BFD, 0xA8C17BFD, 0xD50323BF, RET)
        for part in ("(sign : Pac.Signing (seeReset s).regs)", "(link0 : lr0 = Pac.linkAt s (t.g[30]) t.sp)",
                     "(user0 : ", "(user3 : ", "Recorded.paciaspAt", "Recorded.autiaspAt",
                     "(fun u => atSnap s t u ∧ Pac.SameKey s u)", "keyWords : List Nat := [0, 1, 2, 3]",
                     "have key0 := key.step sign", "have key3 := key2.step sign", "⟨s3,key3⟩"):
            self.assertIn(part, text)
        self.assertNotIn("KeyText", text)                        # Nothing is asked of the rest of the program.

    def test_every_path_of_a_signing_function_carries_the_key(self):   # paciasp; cbz x0, 3; add; autiasp; ret, cut at the add
        text = self.written(0xD503233F, 0xB4000040, ADD, 0xD50323BF, RET, cuts=[2])
        self.assertEqual(text.count("theorem body "), text.count("Pac.SameKey s u)"))
        self.assertEqual(text.count("theorem body "), text.count("Pac.SameKey s v)"))

    def test_other_functions_get_no_premise_on_the_key(self):
        for words in ((ADD, RET), (0xD503245F, ADD, RET)):          # the second begins with bti c
            text = self.written(*words)
            for part in ("KeyText", "Signing", "SameKey"):
                self.assertNotIn(part, text)
            self.assertEqual("public import CertiFFI.Card.Entry.SignRetry\n" in text, words[0] != ADD)
        self.assertIn("stepBtiTimed good det", text)

    def test_find(self):
        entry = dict(name="CertiFFI.Card.X.stepLdp", statement="ReadOK here", doc=None, purpose="step", ops=["ldp"],
                     conclusion=["CertiFFI.Card.Walk.OpStep.Timed"], core=True)
        self.assertEqual([entry], index.find([entry], ["readok"], op="ldp", concludes="Timed", purpose="step", core=True))
        self.assertEqual([], index.find([entry], concludes="imed"))
        json.dumps(entry)


class LongListings(unittest.TestCase):
    """Above 256 instructions the theorems of a listing are proved for 64 instructions at a time. Shorter listings keep their text."""
    def text(self, count, **more):
        words = [0xF9400483 if i % 5 == 4 else 0x91000400 + (i % 4096 << 10) for i in range(count - 1)] + [RET]
        return words, listing.lean("f", 0x10001230, words, listing.rows_of("f", words)[0], "0" * 64, **more)

    def test_short_ones_ask_once(self):
        for more in ({}, {"moved": True}, {"loose": frozenset([4])}):
            _, text = self.text(256, **more)
            self.assertNotIn("CodePieces", text)
            self.assertNotIn("private", text)
            self.assertNotIn("range'", text)
            self.assertIn("] := by\n  decide +kernel\n", text)

    def test_the_pieces_cover_all(self):
        for count in (257, 320, 321, 1004):
            for more in ({}, {"moved": True}):
                words, text = self.text(count, **more)
                found = re.findall(r"theorem words_(\d+) : \(List\.range' (\d+) (\d+)\)\.map listing\.words = \[(.*?)\]", text)
                self.assertEqual([(str(i), str(i), str(min(64, count - i))) for i in range(0, count, 64)], [x[:3] for x in found])
                self.assertEqual(words, [int(w, 16) for x in found for w in x[3].split(", ")])
                self.assertEqual([x[1:3] for x in found], re.findall(r"theorem rows_\d+ : Layout\.rowsIn listing width (\d+) (\d+) = true", text))
                self.assertEqual([x[1:3] for x in found], re.findall(r"theorem aligned_\d+ : \(List\.range' (\d+) (\d+)\)\.all", text))
                whole = re.search(r"theorem words : \(List\.range listing\.count\)\.map listing\.words = \[(.*?)\]", text)[1]
                self.assertEqual(words, [int(w, 16) for w in whole.split(", ")])


if __name__ == "__main__":
    unittest.main()
