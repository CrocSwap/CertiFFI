# SPDX-License-Identifier: Apache-2.0
"""Tests of `check` for the joint claim, without Lean: what the judge is given, what the answer says, what is refused first. The judge's own trials: tricks_joint.py."""
import contextlib
import hashlib
import io
import json
from pathlib import Path
import re
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, fpcr, joint, listing, naming, paths, shifted, stack_guard, stubs, test_shared_libraries, test_stack_guard
from .test_check import compiler, judges, without_lean
from .test_joint_files import COUNT, DATA, F, G, LEN_SLOT, LEN_STUB, file, late_file
from .test_shared_libraries import STUB, STUB_WORDS
from .test_shifted import ADD, RET, TEXT, adrp, bl
from .test_stack_guard import JUMP_SLOT, RELATIVE

MRS, MSR = fpcr.READ, fpcr.WRITE
# What dev has open. The tests here are about check.py with all of it; which part a version really opens stands in judge.lean, and tricks_open.py tries that.
ALL = {"traps", "untold", "threads", "threadKept", "outer", "slots", "described.mayEnd", "fixed", "anywhere", "unalignedLoads", "unalignedStores", "code", "reaches", "signs", "data", "links", "points", "lands", "vars", "guard", "assumed", "exits", "never", "blocks", "arrays", "written", "nullable", "coded", "inputs", "meet", "free18",
       "kept", "answer", "results", "vectors", "listed", "structs", "lists", "handed", "handed.unless", "handed.computed", "handed.array", "handed.each", "handed.node", "structs.more", "structs.is", "structs.endsAt", "structs.until", "structs.texts", "structs.gone", "structs.buffers", "arrays.before", 
       "arrays.after", "arrays.stored", "arrays.belowSP", "arrays.plus", "arrays.wide", "arrays.stop", "arrays.limit", "arrays.more", "length.fixed", "length.reg", "length.endAt", "length.sum", "length.stored", 
       "length.computed", "length.upTo", "length.given", "length.asMany", "length.anywhere", "answer.void", "answer.bits", "answer.wide", "answer.input", "answer.elementAt", "answer.found", 
       "answer.both", "answer.either", "assumed.more", "assumed.twice", "assumed.jumps", "assumed.inner", "assumed.keepsAt", "assumed.behind", "assumed.behindVar", "assumed.described", "assumed.dealing", "assumed.lends", "described.oneHeap", "assumed.system", "choice", "errno", "described.errno", "described.vars", "described.blocks", "described.arrays", "described.float", "described.library", "described.inputs", "described.answer", "described.allowed", 
       "use.read", "use.update", "use.fill", "changed.fixed", "changed.reg", "changed.sum", "changed.computed", "changed.asMany", "counted.reg",
       "known.strlen", "known.strcmp", "known.strchr", "known.memcmp", "known.memmove", "known.memcpy", "known.memset", "known.errnoLocation", "known.free", "known.malloc", "known.calloc", "known.realloc", "known.reallocarray", "gives", "gives.listed", "gives.exits", "gives.own", "gives.moves", "moves.exits", "handed.exits", "gives.exits.anywhere"}


def setUpModule():
    without_lean()
    patch = mock.patch.object(joint, "opened", return_value=ALL)
    patch.start()
    unittest.addModuleCleanup(patch.stop)


READ_OPENED = joint.opened
TOLD = {"function": "g", "memory": [], "variables": [], "double": False, "library": True, "keeps": [], "may_end": False, "format": None, "saved": None, "shared": None, "lends": []}
FOUND = {"outer": [], "pointed": [], "reached": [], "holders": [], "loads": [], "stores": [], "begins": [], "counts": [], "limits": [], "codes": [], "anything": [], "cases": [], "tells": [], "shifts": [], "void": False, "free18": False, "never": False, "choice": "Unit", "points": [], "lands": [], "errno": False, "errnoOf": [], "vectors": "kept", "one_answer": True, "counted": True, "unlisted": [], "system": [], "rooms": [{"function": "strlen", "room": 512}], "structs": [], "exits": [], "pointers": [], "described": [], "lists": [], "handed": [], "takes": None, "also_takes": [], "gives": [], "untold": [], "dark_traps": [], "threads": [], "thread_kept": False, "moved": [], "named": [], "allocators": [], "contracts": [], "any_choice": False, "stack": "fun c x => 544", "max_stack": "544"}
ANSWER = {"claim": joint.CLAIM, "statement": "S", "example": "E", "example_name": "OpenDoor.f.Example.runs", "definitions": [], "meanings": [], "axioms": ["propext"], "may_leave_out": {}, "variables": [True]}
OPTIONS = ("--library", "strlen", "--callee", "g", "--variable", "count")


class Joint(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()

    def asked(self, *options, data=None, found={}, answer={}, text=None, without=(), loose={}):
        """(what check prints or why it stops, the arguments of the judge). Lean is played."""
        elf = self.dir / "p.so"
        elf.write_bytes(data or file())
        for fn in ("f", "g"):
            (self.dir / "OpenDoor" / fn).mkdir(parents=True, exist_ok=True)
            for part in check.PARTS:
                (self.dir / "OpenDoor" / fn / f"{part}.lean").write_text("-- nothing\n")
                if (fn, part) in without:
                    (self.dir / "OpenDoor" / fn / f"{part}.lean").unlink()
            with contextlib.suppress(ValueError, TypeError):
                (self.dir / "OpenDoor" / f"{fn}.lean").write_text(text or listing.describe(elf, fn, loose.get(fn, ()), places=["count"])[1])
        out, self.code = io.StringIO(), None
        given = [*(options[i + 1] for i, o in enumerate(options) if o == "--assumed"), *(x["function"] for x in found.get("pointers", ()))]
        found = ({"errnoOf": [[who, "any"] for who in given]} if given else {}) | found
        argv = ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean", *(options or OPTIONS)]
        with mock.patch.object(check, "run", side_effect=compiler(ANSWER | {"joint": FOUND | found} | answer)) as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                self.code = check.main()
                said = out.getvalue()
            except SystemExit as stop:
                said = str(stop)
        self.started = run.call_args_list
        judge = [c.args for c in run.call_args_list if judges(c.args[0])]
        return said, judge[-1] if judge else None

    def refused(self, why, *options, **how):
        said, judge = self.asked(*options, **how)
        self.assertRegex(said, why)
        self.assertIsNone(judge)

    def test_what_the_statement_leaves_unsaid(self):
        lines = joint.shape_lines([["the array at x0", [1, 2, 1]], ["the array at x3", []]], [["x1", "OpenDoor.f.rule"]], ["those of the 24 bytes at x4 that no field names"],
                                  [["x0", [[1, 255], [300, 300]]], ["the low 8 bits of x1", []]], [[0, [[0, 32]]], [1, [[8, 8]]], [2, [[0, 8], [32, 32]]]], [["x0", 4, 8]], True, True)
        for line, words in zip(lines, ("The array at x0: its length is counted with all 64 bits of x1 and x2.",
                                       "THE BYTES AT x1 say themselves where they end, by a rule of the author's (`coded`): OpenDoor.f.rule. Covered are only bytes that are complete by this rule.",
                                       "MAY HOLD ANYTHING AFTERWARDS: those of the 24 bytes at x4 that no field names.",
                                       "NOT TOLD WHICH: in one of the cases of `answer`, x0 holds one of the values 1 to 255, 300, and the statement doesn't say which.",
                                       "NOT TOLD WHICH: in one of the cases of `answer`, the low 8 bits of x1 hold any value, and",
                                       "OF THE RESULT in x0 `answer` in the statement tells only the low 32 bits.", "OF THE RESULT in x1 `answer` in the statement tells only bits 8 to 15.", "OF THE RESULT in x2 `answer` in the statement tells only the low 8 bits and bits 32 to 63. The others may hold anything, unless `results` in the header says something of them.", "x0 is 4 more than a multiple of 8. A call in which it is not is not covered.", "AFTERWARDS the statement says nothing of x0 (`answer` in the header is `.void`; only `results` there could say something of it), and nothing of x18 (`free18`)."), strict=True):
            self.assertIn(words, line)
        self.assertEqual(joint.shape_lines([], [], [], [], []), [])
        self.assertEqual(joint.shape_lines([], [], [], [], [], limits=[["the array at x0", [1]], ["the array at x2", []]]),
                         ["The array at x0: its greatest length is counted with all 64 bits of x1. If the C type is shorter, such as int, a caller may leave anything in the upper half. Then the statement takes the whole number as the limit, and covers that call only if an end mark comes before it, or if the memory really is that long."])

    def test_models_that_do_not_use_the_choice(self):
        free, fixed = TOLD | {"function": "g", "chosen": True}, TOLD | {"function": "h", "chosen": False}
        line = "The answers of h do NOT depend on `Choice`: what `models` says of it is the same for every member."
        said = "\n".join(joint.described_lines([free, fixed], (), "f", (), True))
        self.assertIn(line, said)
        self.assertIn("The answers of g depend on `Choice`, and the statement holds for every member of that type, see below.", said)
        self.assertNotIn("do NOT depend on `Choice`", "\n".join(joint.described_lines([free], (), "f", (), True)))
        self.assertNotIn("do NOT depend on `Choice`", "\n".join(joint.described_lines([free, fixed], (), "f")))        # Without a type of the author's there is nothing to say.

    def test_who_has_memory_of_its_own(self):
        one = lambda who, **more: TOLD | {"function": who, "library": True, "reviewed": False} | more
        self.assertEqual(joint.own_memory([one("g"), one("h", library=False), one("i", reviewed=True), one("g"), {"function": "k", "library": True}]), ["g", "k"])
        self.assertTrue(joint.own_lines([one("g"), one("h", library=False)])[0].startswith("OWN MEMORY of g: "))
        self.assertEqual(joint.own_lines([one("h", library=False)]), [])

    def test_what_the_list_of_calls_tells_of_a_pointer(self):
        described = [{"function": "g", "memory": [["read", "8 bytes at x0"]]}, {"function": "h", "memory": [["update", "8 bytes at x0"], ["fill", "8 bytes at x1"]]}, {"function": "i", "memory": [["fill", "8 bytes at x1"]]}, {"function": "k", "memory": []}]
        g, h, i = joint.pointers_in_list(described, [])
        reads = "It tells what stands in the memory behind it at that moment, but only where the description says that the called function reads that memory."
        fills = "Of memory that it only fills the list tells no contents: only whether an optional block is there, and how many elements an array has."
        self.assertEqual(g, f"IN THE LIST OF CALLS, for g: of a pointer the list does NOT tell the address. {reads}")
        self.assertEqual(h, f"IN THE LIST OF CALLS, for h: of a pointer the list does NOT tell the address. {reads} {fills}")
        self.assertEqual(i, f"IN THE LIST OF CALLS, for i: of a pointer the list does NOT tell the address. {fills}")
        self.assertEqual(joint.pointers_in_list(described, ["g", "h", "i"]), [])

    def test_a_missing_field_is_never_passed_over(self):
        """An assumption that the judge leaves out must not be missing in the answer without a word."""
        self.assertEqual(self.asked()[0].count("NOT CHECKED"), 0)
        self.assertLessEqual(joint.ASKED, FOUND.keys())
        for field in sorted(joint.ASKED):
            with self.subTest(field), mock.patch.dict(FOUND):
                del FOUND[field]
                self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked()[0])
        body = Path(joint.__file__).read_text().split("    found = result.get(\"joint\")\n")[1]
        self.assertNotIn("found.get(", body.split("\ndef ")[0])
        self.assertEqual({*re.findall(r'\bfound\["(\w+)"\]', body.split("\ndef ")[0])} - joint.ASKED, set())

    def test_the_judge_writes_each_field_that_is_asked_for(self):
        """`FOUND` and `TOLD` are written by hand. The judge puts its answer together field by field, so a field of `JointFound` or `DescribedFound` can be missing there. Then every check would end with NOT CHECKED, or, where joint.py reads the field with `get`, an assumption would be missing in the answer without a word."""
        text, reads = (Path(joint.__file__).parent / "judge.lean").read_text(), Path(joint.__file__).read_text()
        read = {*re.findall(r'\bfound(?: or \{\}\))?(?:\.get\(|\[)"(\w+)"', reads)} - {"found", "whole"}       # These two are of the reviewed list of functions.
        self.assertLessEqual({"lists", "handed", "takes", "gives", "allocators", "contracts", "holders", "untold", "named", "begins", "counts", "limits", "codes", "anything", "cases", "tells", "shifts", "void", "free18", "choice"}, read)
        answer = text[text.index('("joint", .mkObj ['):]
        self.assertEqual([x for x in sorted(read | FOUND.keys()) if f'("{x}", ' not in answer], [])
        told = answer[answer.index('("described", '):answer.index('("structs", ')]
        self.assertEqual([x for x in TOLD if f'("{x}", ' not in told], [])

    def test_lean_reads_the_files_only_in_the_seal(self):
        """This way through `check` has its own file. Lean must still start sealed, on a copy, and the judge without any file of the author."""
        for more, closed in (((), True), (("--not-sealed",), False)):
            said, judge = self.asked(*OPTIONS, *more)
            self.assertIn("THE STATEMENT", said)
            self.assertEqual("NOT SEALED, as you asked" in said, not closed)
            reading = [c.args for c in self.started if not judges(c.args[0])]
            self.assertEqual(sum("-o" in args for args in reading), 8)              # Four files of each of the two functions.
            for args in reading:
                self.assertIsInstance(args[0], check.Lean)
                self.assertEqual(args[0].closed, closed)
                self.assertFalse([x for x in args[1:] if str(self.dir) in str(x)])
            self.assertEqual(judge[1], check.ROOT)
            self.assertFalse([x for x in judge if str(self.dir) in str(x)])

    def test_nothing_else_makes_a_command_for_lean(self):
        """`judged` alone builds the command. A new way through `check` that builds its own would run the author's code unsealed."""
        for name in ("check.py", "joint.py"):
            text = (Path(check.__file__).parent / name).read_text(encoding="utf-8")
            for word in ("= Lean(", "opts.lean.split()", "lean_command(folder", "compile_all(command", "only_own(command"):
                here = [part.split("(")[0] for part in text.split("\ndef ")[1:] if word in part and not part.startswith(word.split("(")[0] + "(")]
                self.assertEqual(here, ["judged"] if name == "check.py" else [], (name, word))

    def test_what_the_judge_is_given(self):
        said, judge = self.asked()
        self.assertEqual(self.code, check.CONDITIONAL, said)
        given = {str(x).split(":")[0]: x for x in judge[8:]}
        self.assertIn("anywhere", judge)
        self.assertIn(f"variable:count:{COUNT}:8:rw", judge)
        self.assertTrue(given["g"].startswith(f"g:{G}:{ADD},{RET}:"))
        self.assertEqual(json.loads(given["joint"][6:]), {"moved": True, "slot": None, "signs": False, "links": [], "far": [{"name": "strlen", "contract": "strlen", "start": LEN_STUB, "calls": [F], "inner": [], "jumps": []}],
                                                               "registers": {"calls": [], "inner": [], "jumps": []}, "codes": [[F, 5], [G, 2]], "loose": [], "guarded": False, "outer": [], "outerCode": [], "ownPlaces": [[COUNT - F, "count"]], "exits": [], "own": [], "formOnly": False})

    def test_what_the_answer_says(self):
        said, _ = self.asked()
        for line in ("CHECKED, CONDITIONAL on strlen, NOT A PASS", "ASSUMED, NOT PROVED: strlen does what the contract Claim.Library.C.strlen", "Called at instruction 0 of f.", f"the slot {LEN_SLOT:#x}. The file names there: strlen",
                     "Bytes below the stack pointer that it may change: 512", "TRUSTED FOR THIS, not proved: before the program starts, the loader finds", "THE FILE: this result is about p.so with sha256 ", "not about another copy, such as an installed one",
                     f"count at {COUNT:#x}, 8 bytes", f"  g at {G:#x} in the file, base + {G:#x} in memory, 2 instructions", "but strlen may change them", "there is a run without interruption", "FOR EVERY LOAD ADDRESS"):
            self.assertIn(line, said)
        self.assertIn("as many bytes as `stack` says, and the caller must have them there:\n  fun c x => 544\n  It is never more than 544", said)
        for line in ("SEVERAL ANSWERS", "CALLS THAT THE STATEMENT", "does not say how many instructions", "FLOATING POINT", "Example.can_hold", "STACK GUARD"):
            self.assertNotIn(line, said)

    def test_what_the_statement_leaves_open(self):
        said, _ = self.asked(found={"one_answer": False, "counted": False, "unlisted": ["strlen"]}, answer={"may_leave_out": {"allowed": "c.x 0 ≠ 0"}})
        for line in ("SEVERAL ANSWERS: ", "CALLS THAT THE STATEMENT DOES NOT TELL: whether, how often, in which order and with which arguments the function calls strlen", "does not say how many instructions",
                     "MAY LEAVE OUT INPUTS", "`c.x 0` is the number in x0"):
            self.assertIn(line, said)

    def test_a_judge_that_leaves_something_out(self):
        for more in (dict(found={"rooms": []}), dict(answer={"variables": []}), dict(answer={"joint": None}), dict(answer={"claim": "X"}), dict(found={"rooms": FOUND["rooms"] * 2})):
            self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked(**more)[0])

    def test_every_call_must_be_given(self):
        self.refused("a call of strlen .*Its code is not in this file: add --library strlen", "--callee", "g", "--variable", "count")
        self.refused("a call of g. The joint claim speaks of every function that is reached", "--library", "strlen", "--variable", "count")
        self.refused(r"\(ADRP \+ load\) reads 8 bytes|takes an address in the program file", "--library", "strlen", "--callee", "g")
        self.refused("--assumed h: no call of it", *OPTIONS, "--assumed", "h")
        self.refused("g is given with --assumed and once more", *OPTIONS, "--assumed", "g")
        with mock.patch.object(joint, "opened", return_value=ALL - {"assumed.described"}):
            self.refused("--assumed is not supported", *OPTIONS, "--assumed", "h")
        self.refused("no call of it", *OPTIONS, "--library", "memcpy")

    def test_a_function_that_is_bound_at_its_first_call(self):
        self.refused("the loader fills the slot .* of strlen at the first call, and it doesn't lead to the linker's table before that. Link the program with -z now", data=file(now=False))
        # With a head of the linker's table that is known, the reading goes on, and the judge gets the slot.
        outside = {}
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p"
            elf.write_bytes(late_file())
            paths.reached(elf, "f", ["g"], library=["strlen"], outside=outside, places=["count"])
        self.assertEqual([(s.name, s.slot, s.late) for s in outside.values()], [("strlen", LEN_SLOT, True)])

    def test_why_a_call_through_a_stub_does_not_count(self):
        self.assertRegex(paths.unfit_stub(shifted.File(file(now=False)), ["f"], "strlen"), "instruction 0 of f calls it, but the loader looks for strlen only when it is called for the first time.*Link the program with -z now")
        self.assertEqual(paths.unfit_stub(shifted.File(file(now=False)), ["f", "g"], "memcpy"), "")
        jumps = mock.Mock(read_one=lambda fn: (0x1000, (ADD, 0x17FFFF00)))
        with mock.patch.object(stubs, "name", side_effect=lambda f, at: "free" if at == 0x1004 - 0x400 else None), mock.patch.object(stubs, "at", side_effect=ValueError("the reason")):
            self.assertEqual(paths.unfit_stub(jumps, ["f"], "free"), "instruction 1 of f jumps to it at the end, but the reason")

    def test_a_jump_into_a_stub_at_the_end(self):
        jumps = mock.Mock(read_one=lambda fn: (0x1000, (ADD, 0x17FFFF00)))
        with mock.patch.object(stubs, "name", side_effect=lambda f, at: "free" if at == 0x1004 - 0x400 else None), mock.patch.object(stubs, "at", side_effect=lambda f, at: at):
            self.assertEqual(stubs.called(jumps, "f"), {1: 0x1004 - 0x400})

    def test_a_function_without_a_contract(self):
        symbols = [("__stack_chk_guard", 0x11, 8), ("__stack_chk_fail", 0x12, 0), ("puts", 0x12, 0), ("maybe", 0x22, 0)]
        self.refused("--library puts: the library has contracts for strlen, ", "--library", "puts", "--callee", "g", "--variable", "count", data=file(symbols=symbols))

    def test_a_listing_of_another_file(self):
        self.refused("is not what `listing` writes for this program file", text="-- another\n")

    def test_loads_that_state_no_alignment(self):
        # `coded` lets a plain load state 1 (`alignedIn` in JointClaim.lean). Lean can't see it if the answer leaves out such a load.
        load, one, called = file(g=(0xF9400000, RET)), ("--any-address", "3"), ("--any-address", "g:0")          # ldr x0, [x0]
        said, judge = self.asked(*OPTIONS, *one, *called, data=load, loose={"f": [3], "g": [0]})
        self.assertRegex(said, r"LOADS AT ANY ADDRESS: .*alignment checking off.*\n  f, instruction 3: ldr, 8 bytes\n  g, instruction 0: ldr, 8 bytes\n")
        self.assertIn("ATTENTION: --any-address is given, but no file says `unalignedLoads`, `unalignedStores` or `coded`", said)
        plain, other = self.asked(*OPTIONS, data=load)
        self.assertNotIn("LOADS AT ANY ADDRESS", plain)
        self.assertNotEqual(judge, other)           # The judge is given the alignments.
        for options, loose in (((), {"f": [3]}), ((), {"g": [0]}), (one, {}), (called, {}), (one, {"g": [0]}), (called, {"f": [3]}), (one, {"f": [3], "g": [0]})):
            with self.subTest(options=options, loose=loose):
                self.refused("is not what `listing` writes for this program file", *OPTIONS, *options, data=load, loose=loose)

    def test_loads_that_must_state_their_alignment(self):
        self.refused("--any-address h:0: h is not f and not a function given with --callee that it reaches", *OPTIONS, "--any-address", "h:0")
        self.refused("--any-address 4: instruction 4 .* is not a load or store", *OPTIONS, "--any-address", "4")
        self.refused("--any-address 9: the function has instructions 0 to 4", *OPTIONS, "--any-address", "9")
        for word in (0xA9400400, 0x78626801):          # ldp x0, x1, [x0]; ldrh w1, [x0, x2]
            with self.subTest(word=hex(word)):
                self.refused("instruction 0 of g: the joint claim allows this only for these loads and stores: ldrU, .*, ldrhPost, ldrReg, strU, stur, strhU, sturh$", *OPTIONS, "--any-address", "g:0", data=file(g=(word, RET)), loose={"g": [0]})

    def test_the_plain_loads_are_those_of_the_claim(self):
        claim = (Path(joint.__file__).resolve().parents[2] / "CertiFFI/Card/Entry/CallSafety/JointClaim.lean").read_text(encoding="utf-8")
        body = claim[claim.index("def plainLoad"):]
        self.assertEqual(re.findall(r"\.(\w+) _", body[:body.index("=> true")]), list(joint.PLAIN_LOADS))
        moving, stores = (re.findall(r"\.(\w+) _", part[:part.index("=> true")]) for name in ("unalignedLoad", "unalignedStore") for part in [claim[claim.index(f"def {name} "):]])
        self.assertEqual((moving, stores), (list(joint.MOVING_LOADS), list(joint.LOOSE_STORES)))
        self.assertLessEqual({*joint.PLAIN_LOADS, *joint.MOVING_LOADS, *joint.LOOSE_STORES}, set(listing.ANY_ADDRESS))

    def test_loads_and_stores_that_the_header_names(self):
        # g: ldrh w1, [x0], #2; ldr w1, [x0], #4; stur xzr, [x0, #12]
        data, loose = file(g=(0x78402401, 0xB8404401, 0xF800C01F, RET)), {"f": [3], "g": [0, 1, 2]}
        given = [x for i in ("3", "g:0", "g:1", "g:2") for x in ("--any-address", i)]
        at = lambda fn, i: {"function": fn, "instruction": i}
        loads, stores = [at("f", 3), at("g", 0), at("g", 1)], [at("g", 2)]
        said, _ = self.asked(*OPTIONS, *given, data=data, loose=loose, found={"loads": loads, "stores": stores})
        first = ("LOADS AT ANY ADDRESS: the listing states no alignment for these loads, and the statement asks for none because of them. "
                 "It holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Name them in your answer:\n"
                 f"  f, instruction 3 ({F + 12:#x}): ldr, 8 bytes\n  g, instruction 0 ({G:#x}): ldrh, 2 bytes\n  g, instruction 1 ({G + 4:#x}): ldr, 4 bytes\n"
                 "Such a load need not be one single access. That nobody else writes there during the call is assumed for these loads as for all others.\n")
        second = ("STORES AT ANY ADDRESS: the listing states no alignment for these stores, and the statement asks for none because of them. "
                  "It holds for them in ordinary memory and with alignment checking off, as Linux sets it for programs. Name them in your answer:\n"
                  f"  g, instruction 2 ({G + 8:#x}): stur, 8 bytes\n"
                  "Such a store need not be one single access. The result speaks of the memory when the function ends; what somebody else reads there in between, it does not say.\n")
        self.assertIn(first + second, said)
        self.assertNotIn("KEEPS ITS OWN CONDITIONS", said)
        begins = [["the block at x1", 8], ["the array at x0", 4], ["the array at x2", 1]]
        own = ("THE MEMORY IN THE HEADER KEEPS ITS OWN CONDITIONS, whatever stands above. A call that breaks one of them is not covered:\n"
               "  the block at x1 must begin at a multiple of 8.\n  the array at x0 must begin at a multiple of 4.\n  the array at x2 may begin at an odd address, too.\n")
        self.assertIn(first + second + own, self.asked(*OPTIONS, *given, data=data, loose=loose, found={"loads": loads, "stores": stores, "begins": begins})[0])
        chain = {"nodes": [{"size": 24, "align": 8, "fields": [[0, [8, [1, []]]]], "written": False}], "links": [{"source": 0, "offset": 8, "target": 0, "into": 0}], "first": [[["x3", 0], 0]], "orders": [], "ends": True}
        beside, _ = self.asked(*OPTIONS, *given, data=data, loose=loose, found={"loads": loads, "stores": stores, "begins": begins, "lists": [chain]})
        self.assertIn(own + "  each node of the list whose first pointer is the 8 bytes at offset 0 behind x3 must begin at a multiple of 8.\n", beside)
        old, _ = self.asked(*OPTIONS, *given[:2], data=data, loose={"f": [3]}, found={"begins": begins})         # Only the option, no list: the old way through `coded`.
        self.assertIn("LOADS AT ANY ADDRESS", old)
        self.assertIn(own, old)
        plain, _ = self.asked(found={"begins": begins})                      # Without such a load the conditions stand there, too.
        self.assertIn("WHERE THE MEMORY IN THE HEADER BEGINS. A call that breaks one of these conditions is not covered:\n  the block at x1 must begin at a multiple of 8.\n  the array at x0 must begin at a multiple of 4.\n", plain)
        self.assertNotIn("KEEPS ITS OWN CONDITIONS", plain)
        self.assertNotIn("the array at x2", plain)
        self.assertNotIn("WHERE THE MEMORY", self.asked(found={"begins": begins[2:]})[0])
        for wrong in ([["the array at x0"]], [["the array at x0", "4"]], [["the array at x0", 0]]):
            self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked(found={"begins": wrong})[0])
        self.assertEqual(said.count("AT ANY ADDRESS: the listing"), 2)          # Not a second time from the option.
        # The header and the option must name the same ones, whichever has more.
        for found, words in (({"loads": loads[1:], "stores": stores}, "Only --any-address names: instruction 3 of f. Only the header names: none"),
                             ({"loads": loads, "stores": []}, "Only --any-address names: instruction 2 of g. Only the header names: none"),
                             ({"loads": [at("f", 0), *loads], "stores": stores}, "Only --any-address names: none. Only the header names: instruction 0 of f"),
                             ({"loads": [at("f", 2), *loads[1:]], "stores": stores}, "Only --any-address names: instruction 3 of f. Only the header names: instruction 2 of f")):
            with self.subTest(words):
                said, _ = self.asked(*OPTIONS, *given, data=data, loose=loose, found=found)
                self.assertIn("NOT CHECKED: --any-address and the header", said)
                self.assertIn(words, said)
        said, _ = self.asked(found={"loads": [at("f", 3)]})          # The option is not given at all.
        self.assertIn("Only --any-address names: none. Only the header names: instruction 3 of f", said)
        for found in ({"loads": [at("h", 0)]}, {"stores": [at("g", 9)]}, {"loads": [at("g", "0")]}):
            with self.subTest(found=found):
                self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked(found=found)[0])
        with mock.patch.dict(FOUND):
            del FOUND["stores"]
            self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked()[0])
        with mock.patch.dict(FOUND):
            del FOUND["begins"]
            self.assertIn("NOT CHECKED: the judging program did not answer for everything", self.asked()[0])

    def test_a_called_function_without_the_joint_claim(self):
        elf = self.dir / "fixed"
        elf.write_bytes(test_shared_libraries.program(words=(ADD, RET)))
        with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--any-address", "g:0"]), self.assertRaisesRegex(SystemExit, "only together with --joint"):
            check.main()

    def test_where_calls_and_jumps_stand(self):
        class Stub:
            name, at = "strlen", LEN_STUB
        jump = lambda pc: bl(pc, LEN_STUB) & 0x7fffffff
        codes = {"f": (F, [bl(F, LEN_STUB), bl(F + 4, G), jump(F + 8)]), "g": (G, [bl(G, LEN_STUB), ADD, jump(G + 8)])}
        self.assertEqual(joint.far(codes, {("f", 0): Stub}), [dict(name="strlen", contract="strlen", start=LEN_STUB, calls=[F, G], inner=[G + 8], jumps=[F + 8])])

    def test_a_function_that_is_only_described(self):
        """g stands in the file, and the statement assumes it by the author's description: no code of it is compared, and it brings no files."""
        options = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count")
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD]}
        said, judge = self.asked(*options, found=found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertFalse([x for x in judge if str(x).startswith("g:")])
        facts, = [json.loads(str(x)[6:]) for x in judge if str(x).startswith("joint:")]
        self.assertIn({"name": "g", "contract": "", "start": G, "calls": [F + 4], "inner": [], "jumps": []}, facts["far"])
        for words in ("CONDITIONAL on g and strlen, NOT A PASS", "ASSUMED, NOT PROVED: g does what its description in the statement says", "The author of the proof wrote this description. Nobody has compared it with the code",
                      f"the address {G:#x}", "Bytes below the stack pointer that it may change: 32", "The code of g stands in this file. This check has only searched it, and what it calls, for a system call."):
            self.assertIn(words, said)
        self.assertNotIn("Claim.Library.C.g", said)
        self.assertIn("did not answer for everything", self.asked(*options)[0])           # The judge says nothing about g.

    def test_a_reviewed_description(self):
        """What check says about a description of the library's reviewed list, and about one that uses its answers."""
        one = TOLD | {"function": "strtod", "double": True, "reviewed": True, "chosen": True, "follows": []}
        two = TOLD | {"reviewed": False, "chosen": True, "follows": ["strtod"]}
        self.assertEqual(joint.by_author([one]), "")
        self.assertIn("What g does was written by the author", joint.by_author([one, two]))
        said = "\n".join(joint.described_lines([one, two], (), "f", ["setlocale"]))
        for words in ("THE DESCRIPTION of g uses the answers of strtod", "the same text gives the same number during one call of f, from its start to its end", "This program file names setlocale", "Another call of f may have another choice"):
            self.assertIn(words, said)
        self.assertNotIn("EVERY call", said)
        # One fixed answer, by the author's own description: the old sentence, and the limit in its stronger form.
        said = "\n".join(joint.described_lines([one | {"reviewed": False, "chosen": False}], (), "f"))
        self.assertIn("the same text gives the same number in EVERY call", said)
        self.assertNotRegex(said, "This program file names|during one call")
        far, stub = [dict(name="strtod", contract="", start=G, calls=[F], inner=[], jumps=[])], {("f", 0): stubs.Inside("strtod", G, False)}
        for reviewed, wanted, other in ((["strtod"], "from the library's reviewed list", "The author of the proof wrote"), ([], "The author of the proof wrote", "reviewed list")):
            text = "\n".join(joint.far_lines(far, [{"function": "strtod", "room": 16384}], stub, {"f": (F, [0, RET])}, reviewed=reviewed))
            self.assertIn(wanted, text)
            self.assertNotIn(other, text)
            self.assertIn("The author chose this number", text)
        # What a function keeps for itself: one paragraph, and each line that says "unchanged" names it. Not for the C library's own functions.
        self.assertIn("(see OWN MEMORY)", joint.system_lines("g", 0, False)[1])
        text = "".join(joint.own_lines([one, two | {"library": True}, two | {"function": "h", "library": True}, two | {"function": "k", "library": False}], True))
        self.assertIn("OWN MEMORY of g and h: what these functions keep for themselves", text)
        self.assertIn("nor with a block that is given out", text)
        self.assertNotIn("given out", "".join(joint.own_lines([two | {"library": True}])))
        self.assertEqual(joint.own_lines([one, two | {"library": False}]), [])
        for name in ("getpriority", "setpriority", "write", "epoll_ctl"):
            self.assertNotIn("OWN MEMORY", "".join(joint.system_lines(name, 64, False, True, True)))
            text = "\n".join(joint.system_lines(name, 64, False, True, True))
            self.assertNotIn("author", text.replace("The author chose this number", ""))
            self.assertIn(joint.LISTED[name][1], text)
            self.assertEqual("machine code of musl 6e18672e and of glibc 2.39" in text, name.endswith("priority"))
        self.assertIn("Claim.Library.C.epollCtlSays", text)
        # A function of the file itself: the name alone is enough only in a file with fixed addresses, as for --library.
        self.assertEqual((joint.own_functions(True, stub, b""), joint.own_functions(False, stub, b"")), (["strtod"], []))
        # Unless the file IS a C library in which two readers have read this function: the whole sha256, the name and the address must fit.
        name, at, data = "getpriority", (0x3a << 12) + 0x9b0, b"the C library"
        with mock.patch.dict(joint.READ_HERE, {(hashlib.sha256(data).hexdigest(), name): at}):
            for other, inside, own in ((data, stubs.Inside(name, at, False), []), (data + b"!", stubs.Inside(name, at, False), [name]), (data, stubs.Inside(name, at + 4, False), [name]),
                                       (data, stubs.Inside(name, at, True), [name]), (data, stubs.Inside("strtod", at, False), ["strtod"])):
                self.assertEqual(joint.own_functions(True, {("f", 0): inside}, other), own)
        self.assertEqual(joint.READ_HERE, {(joint.MUSL, "getpriority"): (0x3a << 12) + 0x9b0, (joint.MUSL, "setpriority"): (0x3b << 12) + 0xf30})
        self.assertEqual((len(joint.MUSL), joint.MUSL[:8]), (64, "6e18672e"))
        far, inside = [dict(name=name, contract="", start=at, calls=[F], inner=[], jumps=[])], {("f", 0): stubs.Inside(name, at, False)}
        for more, here in (({"reviewed": [name], "here": {name}}, True), ({"reviewed": [name]}, False), ({"here": {name}}, False)):
            text = "\n".join(joint.far_lines(far, [{"function": name, "room": 64}], inside, {"f": (F, [0, RET])}, **more))
            self.assertEqual(f"Its code stands in this file at {at:#x}; two readers have read it there" in text, here)
            self.assertEqual("Nobody has compared it with the code.\n" in text + "\n", not here)
        # The judge calls something reviewed that joint.py doesn't know.
        said, _ = self.asked("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count",
                             found={"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD | {"reviewed": True}]})
        self.assertIn("did not answer for everything", said)

    def test_the_reviewed_clock_and_lock(self):
        """One time for the whole call: check says each time that this is assumed, for it can't see a loop. And which library one reader has looked at."""
        clock, lock = (TOLD | {"function": name, "library": True, "reviewed": True, "chosen": name == "clock_gettime", "follows": []} for name in ("clock_gettime", "pthread_mutex_lock"))
        said = "\n".join(joint.described_lines([clock, lock], (), "f"))
        for words in ("ASSUMED, NOT PROVED: AT MOST ONCE. f calls clock_gettime at most once during one call of f, from its start to its end.", "THIS CHECK CAN'T SEE WHETHER THAT PLACE LIES IN A LOOP"):
            self.assertEqual(said.count(words), 1)
        for others in ([lock], [clock | {"reviewed": False}]):          # The author's own description may give a time for each call; what it says is the author's.
            self.assertNotIn("AT MOST ONCE", "\n".join(joint.described_lines(others, (), "f")))
        for name in ("clock_gettime", "pthread_mutex_lock", "pthread_mutex_unlock"):
            text = "\n".join(joint.system_lines(name, 4096, False, False, True))
            self.assertNotIn("author", text.replace("The author chose this number", ""))
            self.assertIn(joint.LISTED[name][1], text)
            self.assertIn("One reader, not the one who wrote it, has compared it with the machine code of glibc 2.39 (Ubuntu, 0f1905dc).", text)
            self.assertIn(f"Claim.Library.C.{joint.LISTED[name][0]}Says in CertiFFI/Card/Entry/CallSafety/LibraryDescribedLock.lean", text)
            self.assertNotIn("musl", text)
            self.assertEqual("(the vDSO). The same reader has read that of Linux 7.0.0-1019-nvidia only" in text, name == "clock_gettime")
            self.assertEqual("This can happen whenever another thread is waiting for the lock." in text, name == "pthread_mutex_unlock")
        self.assertEqual({name for name, (front, _) in joint.LISTED.items() if front in joint.IN_LOCK}, {"clock_gettime", "pthread_mutex_lock", "pthread_mutex_unlock"})
        self.assertIn("CallSafety/LibraryDescribed.lean", joint.from_list("strtod"))

    def test_the_reviewed_print_functions(self):
        """The condition on the stream stands in words only. So check prints it with every result, word for word as the library has it at both models."""
        words = joint.STREAM.split("not checked: ", 1)[1]
        library = (Path(joint.__file__).parents[2] / "CertiFFI/Card/Entry/CallSafety/LibraryDescribedPrint.lean").read_text(encoding="utf-8")
        self.assertEqual(library.count("THE CONDITION THAT NO FIELD SAYS: " + words + "\n"), 2)
        for format, shown in (([0x25, 0x73, 10], r"'%s\n'"), ([], "''"), (None, None)):          # The judge gives the bytes; an empty format is one, too.
            said = "\n".join(joint.described_lines([TOLD | {"function": "__fprintf_chk", "library": True, "reviewed": True, "chosen": False, "follows": [], "format": format}]))
            self.assertEqual(f"THE DESCRIPTION of __fprintf_chk is for ONE format, {shown}." in said, shown is not None)
            self.assertEqual("ONE format" in said, shown is not None)
        for name in ("__fprintf_chk", "fputc"):
            text = "\n".join(joint.system_lines(name, 4096, False, False, True))
            self.assertEqual(text.count(words), 1)
            self.assertIn("NOT READ: the layer below", text)
            self.assertIn(f"Claim.Library.C.{joint.LISTED[name][0]}Says in CertiFFI/Card/Entry/CallSafety/LibraryDescribedPrint.lean", text)
            self.assertNotIn(words, "\n".join(joint.system_lines(name, 4096, False)))          # The author's own description: there the author has to say it.

    def test_the_reviewed_erasing_function(self):
        """What the caller owes, and what nobody says about copies, stands in words with every result; and each function of the list stands in the file that check names."""
        name, words = "__explicit_bzero_chk", joint.LISTED["__explicit_bzero_chk"][1]
        for part in ("The proof has shown both at each call. For a larger n the real function ENDS THE PROGRAM.", "no copy of the old bytes is left elsewhere, in registers or on the stack", joint.READ_ONCE):
            self.assertIn(part, words)
        far, stub = [dict(name=name, contract="", start=G, calls=[F], inner=[], jumps=[])], {("f", 0): stubs.Inside(name, G, False)}
        listed, own = ("\n".join(joint.far_lines(far, [{"function": name, "room": 64}], stub, {"f": (F, [0, RET])}, **more)) for more in ({"reviewed": [name]}, {}))
        self.assertEqual((listed.count(words), own.count(words)), (1, 0))          # Not with a description of the author's own.
        self.assertIn("Claim.Library.C.explicitBzeroChkSays in CertiFFI/Card/Entry/CallSafety/LibraryDescribedErase.lean", listed)
        for name, (front, _) in joint.LISTED.items():
            file = joint.from_list(name).split("Says in ")[1].split(")")[0]
            self.assertIn(f"def {front}Says ", (Path(joint.__file__).parents[2] / file).read_text(encoding="utf-8"), name)

    def test_the_eleven_whose_code_nobody_has_read(self):
        """What was looked at and what was not stands with every result, and what the function leaves open, too."""
        self.assertEqual(len(joint.IN_TEXT + joint.IN_CLOSE), 11)
        for name, (front, words) in joint.LISTED.items():
            told = joint.from_list(name)
            self.assertEqual("NOBODY HAS READ THE MACHINE CODE" in told, front in joint.IN_TEXT + joint.IN_CLOSE, name)
            self.assertEqual("NO ZERO BYTE STANDS AT ITS END" in told, name in ("strncpy", "__strncpy_chk"), name)
            if front in joint.IN_TEXT:
                self.assertEqual("ENDS THE PROGRAM" in told, name.endswith("_chk"), name)
                self.assertIn("NULL", told)
                self.assertNotIn(name, joint.NO_CALLS_READ)          # Nobody has looked for system calls, so the answer must not say so.
        for words in ("The call must come back.", "No transfer that is still running", "changes no memory of the program", "whether the number of the descriptor is free", "whether data reached the file"):
            self.assertIn(words, joint.from_list("close"))
        self.assertIn("up to 2,192 bytes", joint.from_list("strstr"))
        self.assertIn(f"at least {joint.LOADER_ROOM}.", joint.from_list("strstr"))

    def test_the_reviewed_copying_function(self):
        """What the caller owes stands in words with every result, but only with the reviewed description."""
        name, words = "__memcpy_chk", joint.LISTED["__memcpy_chk"][1]
        for part in ("The proof has shown all this at each call. For a larger n the real function ENDS THE PROGRAM.", "two areas that share no byte", joint.READ_ONCE):
            self.assertIn(part, words)
        far, stub = [dict(name=name, contract="", start=G, calls=[F], inner=[], jumps=[])], {("f", 0): stubs.Inside(name, G, False)}
        listed, own = ("\n".join(joint.far_lines(far, [{"function": name, "room": 64}], stub, {"f": (F, [0, RET])}, **more)) for more in ({"reviewed": [name]}, {}))
        self.assertEqual((listed.count(words), own.count(words)), (1, 0))
        self.assertIn("Claim.Library.C.memcpyChkSays in CertiFFI/Card/Entry/CallSafety/LibraryDescribedCopy.lean", listed)

    def test_the_reviewed_function_that_prints_into_memory(self):
        """The condition on registered conversions stands in words only, in the library and in the answer, there once. The format stands in x4, and the answer says where its arguments stand."""
        name, words = "__vsnprintf_chk", joint.LISTED["__vsnprintf_chk"][1]
        library = (Path(joint.__file__).parents[2] / "CertiFFI/Card/Entry/CallSafety/LibraryDescribedFormat.lean").read_text(encoding="utf-8")
        condition, = (line for line in library.split("\n") if line.startswith("THE CONDITION THAT NO FIELD SAYS: "))
        said, = joint.printf_lines([name], [])
        for text in (condition, said):
            self.assertRegex(text, r"no part of the program.* has registered .*conversions of its own .*even (for )?`?%d")
        for part in ("The proof has shown all this at each call. For a larger n the real function ENDS THE PROGRAM.", "nothing is said about the n bytes at the target", joint.READ_VSNPRINTF):
            self.assertIn(part, words)
        listed, own = ("\n".join(joint.system_lines(name, 16384, False, False, reviewed)) for reviewed in (True, False))
        self.assertEqual((listed.count(words), own.count(words)), (1, 0))
        self.assertIn("Claim.Library.C.vsnprintfChkSays in CertiFFI/Card/Entry/CallSafety/LibraryDescribedFormat.lean", listed)
        entry = TOLD | {"function": name, "library": True, "reviewed": True, "chosen": False, "follows": [], "format": [0x25, 0x75]}
        for saved in (0, 3):
            said = "\n".join(joint.described_lines([entry | {"saved": saved}]))
            self.assertIn("is for ONE format, '%u'. The proof has shown that x4 points to exactly this text at each call.", said)
            self.assertIn(f"through the `va_list` at x5: the first {saved} from registers whose values a function has saved in memory, any others from the stack.", said)
        said = "\n".join(joint.described_lines([entry | {"function": "__fprintf_chk", "saved": None}]))
        self.assertIn("The proof has shown that x2 points to exactly this text", said)
        self.assertNotIn("va_list", said)

    def test_who_has_looked_for_system_calls(self):
        """The words hang on the name AND on the reviewed description. A name that is not on the list gets the old line."""
        looked, nobody = "That it makes no system call is part of the reviewed description, and somebody has looked for it in the machine code of glibc 2.39 (Ubuntu 2.39-0ubuntu8.9). Nobody has proved it. For another library or version somebody has to look again.", {None: "The search for system calls in {0} could not follow every call or jump. If {0} makes one, ", 0x10020000: "Nobody has looked whether {} makes system calls. If it does, "}
        for name, reviewed, right in (("__explicit_bzero_chk", True, True), ("__explicit_bzero_chk", False, False), ("__memcpy_chk", True, True), ("__memcpy_chk", False, False), ("strtod", True, True), ("strtod", False, False), ("fputc", True, False), ("g", False, False)):
          for slot in nobody:                   # None: its code stands in the file, and has been searched. Else a stub.
            with self.subTest(name, reviewed=reviewed, slot=slot):
                far, stub = [dict(name=name, contract="", start=G, calls=[F], inner=[], jumps=[])], {("f", 0): stubs.Inside(name, G, False) if slot is None else stubs.Stub(name, G, slot, None, None)}
                said = "\n".join(joint.far_lines(far, [{"function": name, "room": 64}], stub, {"f": (F, [0, RET])}, unseen=[name], reviewed=[name] if reviewed else []))
                self.assertEqual((said.count(looked), *(said.count(nobody[s].format(name)) for s in (slot, 0x10020000 if slot is None else None))), (1, 0, 0) if right else (0, 1, 0))
        judge = (Path(joint.__file__).parent / "judge.lean").read_text(encoding="utf-8").split("def reviewedNames ")[1].split("\n\n")[0]
        rows = dict(re.findall(r'\("(\w+)", "\w+", (quiet|system), (?:true|false)\)', judge))
        self.assertEqual({*rows}, {*joint.LISTED})
        for name, how in joint.NO_CALLS_READ.items():
            with self.subTest(name):
                self.assertEqual(rows[name], "quiet")
                self.assertRegex(how, r"^(READ|only LOOKED THROUGH BY SCRIPT) by a second AI agent, .*libc\.so\.6")

    def test_the_handbook_names_all_reviewed_functions(self):
        """And the files to import for them, but for the first one."""
        page = (Path(joint.__file__).parents[2] / "docs/by-hand/joint-claim.md").read_text(encoding="utf-8")
        line, = (x for x in page.split("\n") if "the library has a reviewed description" in x)
        self.assertEqual(set(re.findall(r"`(\w+)`", line.split("the library has a reviewed description")[0])), {*joint.LISTED})
        for name in joint.LISTED:
            module = joint.from_list(name).split("Says in ")[1].split(".lean)")[0].replace("/", ".")
            self.assertTrue(module.endswith(".LibraryDescribed") or f"`{module}`" in line, name)

    def test_one_function_described_several_times(self):
        """The answer names the calls of each entry, and says for each whether it is the library's description or the author's. Nobody has compared the entries with each other."""
        places, start = [F, F + 4, F + 8], G
        entry = lambda name, reviewed, calls, **more: TOLD | {"function": name, "reviewed": reviewed, "chosen": False, "follows": [], "calls": calls} | more
        def far(name, entries, system=True):
            its, stub = [dict(name=name, contract="", start=start, calls=places, inner=[], jumps=[])], {("f", 0): stubs.Inside(name, start, False)}
            return "\n".join(joint.far_lines(its, [{"function": name, "room": 16384}], stub, {"f": (F, [0, 0, 0, RET])}, [name] * system, reviewed=[name] * all(x["reviewed"] for x in entries), own=[name], several={name: entries} if len(entries) > 1 else {}))
        warning = "ONE FUNCTION, SEVERAL DESCRIPTIONS: nobody has compared them with each other. If for the same arguments and the same memory they can't both be true, at least one is false for an ordinary function, and then this result says NOTHING."
        by_list, by_author = "from the library's reviewed list (Claim.Library.C.", "The author of the proof wrote"
        # Two formats, both reviewed: no warning, each format with its calls.
        both = [entry("__fprintf_chk", True, places[:2], format=[0x25, 0x64, 10]), entry("__fprintf_chk", True, places[2:], format=[0x25, 0x73])]
        text = far("__fprintf_chk", both)
        for words in ("THE STATEMENT DESCRIBES IT 2 TIMES, each time for other calls.", rf"FOR THE CALLS AT {F:#x} (instruction 0 of f), {F + 4:#x} (instruction 1 of f): a description of the library's reviewed list, for the format '%d\n'.",
                      f"FOR THE CALL AT {F + 8:#x} (instruction 2 of f): a description of the library's reviewed list, for the format '%s'.", by_list):
            self.assertEqual(text.count(words), 1, words)
        self.assertNotIn("SEVERAL DESCRIPTIONS", text)
        self.assertNotIn(by_author, text)
        said = "\n".join(joint.described_lines(both, ["__fprintf_chk"], "f"))
        self.assertIn(rf"THE DESCRIPTION of __fprintf_chk (where it is called at {F:#x}, {F + 4:#x}) is for ONE format, '%d\n'. The proof has shown that x2 points to exactly this text at each of these calls.", said)
        self.assertIn(f"THE DESCRIPTION of __fprintf_chk (where it is called at {F + 8:#x}) is for ONE format, '%s'.", said)
        self.assertEqual(joint.by_author(both), "")
        # One of the library, one of the author, with system calls and without.
        mixed = [entry("fputc", True, places[:2]), entry("fputc", False, places[2:])]
        for system in (True, False):
            text = far("fputc", mixed, system)
            for words in (f"FOR THE CALLS AT {F:#x}, {F + 4:#x}: This description is from the library's reviewed list", f"FOR THE CALLS AT {F + 8:#x}: The author of the proof wrote this description.",
                          f"FOR THE CALL AT {F + 8:#x} (instruction 2 of f): a description that THE AUTHOR OF THE PROOF wrote.", warning):
                self.assertEqual(text.count(words), 1, words)
            self.assertEqual("(see OWN MEMORY)" in text or "But see OWN MEMORY." in text, True)
        self.assertEqual(joint.by_author(mixed), f". What fputc (where it is called at {F + 8:#x}) does was written by the author of this proof, not taken from the library's reviewed list")
        self.assertIn("OWN MEMORY of fputc: what this function keeps for itself", joint.own_lines(mixed)[0])
        # All by the author: the warning. Its own memory is told once.
        own = [entry("tenfold", False, [at]) for at in places]
        text = far("tenfold", own)
        self.assertEqual((text.count(warning), text.count("THE STATEMENT DESCRIBES IT 3 TIMES"), text.count("The author of the proof wrote all of them.")), (1, 1, 1))
        self.assertNotIn(by_list, text)
        self.assertIn("OWN MEMORY of tenfold: what this function keeps", joint.own_lines(own)[0])
        self.assertIn("the same one in EVERY call that the same description is for. A function", "\n".join(joint.described_lines(own)))
        self.assertIn("the same one in EVERY call. A function", "\n".join(joint.described_lines([entry("tenfold", False, [])])))
        # One entry: nothing of all this.
        text = far("fputc", [entry("fputc", True, [])])
        self.assertNotRegex(text, "FOR THE CALL|SEVERAL|TIMES, each time")
        # What the judge says must fit the program file.
        program = lambda name, **more: [dict(name=name, contract="", start=start, calls=places, inner=[], jumps=[]) | more]
        fit = joint.entries_fit
        self.assertTrue(fit(mixed, program("fputc")) and fit(own, program("tenfold")) and fit([entry("fputc", True, [])], program("fputc")))
        self.assertTrue(fit([entry("clock_gettime", False, places[:1]), entry("clock_gettime", False, places[1:])], program("clock_gettime")))
        for wrong, functions in (([entry("fputc", True, places)], program("fputc")), (mixed, program("g")), (mixed, program("fputc", contract="strlen")), (mixed, program("fputc", jumps=[F + 12])), (mixed, program("fputc", inner=[F + 12])),
                                 (mixed, program("fputc", calls=[*places, F + 12])), ([mixed[0], entry("fputc", False, places[1:])], program("fputc")), ([mixed[0], entry("fputc", False, [])], program("fputc", calls=places[:2])),
                                 ([entry("clock_gettime", True, places[:1]), entry("clock_gettime", False, places[1:])], program("clock_gettime"))):
            self.assertFalse(fit(wrong, functions))
        said, _ = self.asked("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count", found={"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD | {"calls": [F + 4]}] * 2})
        self.assertIn("did not answer for everything", said)

    def test_what_a_description_reads_and_gives(self):
        options, rooms = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}]
        text = "elements of 1 byte at x0, up to the first one that is 0, this one included"
        said, _ = self.asked(*options, found={"rooms": rooms, "described": [TOLD | {"memory": [["read", text]], "double": True}]})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        verdict, = [line for line in said.splitlines() if line.startswith("CHECKED")]
        self.assertIn("NOT A PASS. What g does was written by the author of this proof, not taken from the library's reviewed list. Nobody has proved", verdict)
        for words in (f"THE DESCRIPTION of g: it reads {text}. xN is the register at the call of g, not at the start of the checked function.", "its result is a double in v0, and FPCR is 0 before and after",
                      "THE DESCRIPTION of g: it may change memory of the C library, for example `errno`. Memory that the description does not name must stay as it is.", "assumed to give the same one in EVERY call"):
            self.assertIn(words, said)
        self.assertNotIn("of the program's variables", said)
        for which, words in (([["count", False]], "it reads count."), ([["count", True]], "it may read and change count."),
                             ([["limit", False], ["count", True], ["other", False]], "it reads limit, other and may read and change count.")):
            said, _ = self.asked(*options, found={"rooms": rooms, "described": [TOLD | {"variables": which}]})
            self.assertIn(f"THE DESCRIPTION of g: of the program's variables {words} Every other variable of the program must stay as it is.", said)
        # Without a description nothing of this is said.
        said, _ = self.asked("--joint", "--callee", "g", "--library", "strlen", "--variable", "count")
        self.assertNotRegex(said, "THE DESCRIPTION|reviewed list|EVERY call")
        # The judge must speak of each described function, and of no other.
        for described in ([], [TOLD | {"function": "strlen"}], [TOLD, TOLD | {"function": "h"}]):
            self.assertIn("did not answer for everything", self.asked(*options, found={"rooms": rooms, "described": described})[0])

    def test_the_condition_for_printf(self):
        for who in ("printf", "snprintf", "fprintf", "vsnprintf", "__snprintf_chk", "__vfprintf_chk", "__vsnprintf_chk", "vasprintf", "_IO_printf", "_IO_vfprintf", "__vsnprintf_internal", "__obstack_vprintf_chk", "__syslog_chk", "snprintf@plt", "swprintf"):
            line, = joint.printf_lines(["strlen", who, "write"])
            for words in (f"A CONDITION FOR {who}, assumed and not checked: no part of the program, no library either, has registered conversions of its own", "even for %d"):
                self.assertIn(words, line)
            self.assertNotIn("NAMES", line)
        line, = joint.printf_lines(["printf", "snprintf"], ["register_printf_specifier"])
        self.assertIn("printf and snprintf, assumed", line)
        self.assertIn("THIS PROGRAM FILE NAMES register_printf_specifier. This check has not looked whether anything calls it", line)
        for who in ("puts", "strtod", "my_printf", "printf_all", "printf_size", "parse_printf_format", "_dl_printf", "scanf", "register_printf_function"):
            self.assertEqual(joint.printf_lines([who]), [], who)
        # In the whole answer: only for a function of that name, whether or not it may make system calls.
        for system in ([], ["g"]):
            options, more = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), dict(found={"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD], "system": system})
            said, _ = self.asked(*options, **more)
            self.assertEqual(self.code, check.CONDITIONAL, said)
            self.assertNotIn("A CONDITION FOR", said)
            with mock.patch.object(joint, "PRINTF", re.compile("g")), mock.patch.object(joint, "REGISTER", ("g",)):
                said, _ = self.asked(*options, **more)
            self.assertIn("A CONDITION FOR g, assumed and not checked", said)
            self.assertIn("THIS PROGRAM FILE NAMES g. This check has not looked whether anything calls it", said)

    def test_what_a_description_changes(self):
        """Each use has a sentence of its own, so nobody can take a changed block for one that is only read."""
        options, rooms = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}]
        asked = lambda *memory: self.asked(*options, found={"rooms": rooms, "described": [TOLD | {"memory": [list(x) for x in memory]}]})[0]
        behind = " xN is the register at the call of g, not at the start of the checked function. The proof has shown at each call that this memory is there"
        read, changed, filled = f"it reads A.{behind}.\n", f"it reads and may change B.{behind} and may be written.\n", f"it may write C, and the statement says nothing of what stood there before.{behind} and may be written.\n"
        left = "What g leaves in the memory that it changes is said by its model in `models` and, where a range is named above, by that range."
        for memory, there in (((), ()), ((("read", "A"),), (read,)), ((("update", "B"),), (changed, left)), ((("fill", "C"),), (filled, left)), ((("fill", "C"), ("read", "A"), ("update", "B")), (read, changed, filled, left))):
            said = asked(*memory)
            self.assertEqual(self.code, check.CONDITIONAL, said)
            for words in (read, changed, filled, left):
                self.assertEqual(words in there, words in said, (memory, words))
        self.assertIn("it reads A; D.", asked(("read", "A"), ("read", "D")))
        # A use that joint.py doesn't know, or an entry without one, is never passed over.
        for wrong in (("scratch", "A"), ("", "A"), ("read",), ("read", "A", "B")):
            self.assertIn("did not answer for everything", asked(wrong))

    def test_a_function_of_another_library_may_change_its_memory(self):
        """strlen is behind a stub, g stands in the file. Only for g may the description say that the library's memory stays."""
        never = {"library": False}
        with mock.patch.dict(joint.CONTRACTS, clear=True):
            options, rooms = ("--joint", "--assumed", "strlen", "--callee", "g", "--variable", "count"), [{"function": "strlen", "room": 512}]
            said, _ = self.asked(*options, found={"rooms": rooms, "described": [TOLD | never | {"function": "strlen"}]})
            self.assertIn("NOT CHECKED: the description of strlen says that it never changes memory of the C library", said)
            self.assertIsNone(self.code)
            said, _ = self.asked(*options, found={"rooms": rooms, "described": [TOLD | {"function": "strlen"}]})
            self.assertEqual(self.code, check.CONDITIONAL, said)
        said, _ = self.asked("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count", found={"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD | never]})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertIn("THE DESCRIPTION of g: it may not change memory of the C library", said)

    def test_a_described_function_that_may_make_system_calls(self):
        options = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count")
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD], "system": ["g"]}
        said, _ = self.asked(*options, found=found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        own = said[said.index("ASSUMED, NOT PROVED: g does what"):]
        self.assertIn("IT MAY MAKE SYSTEM CALLS", own.splitlines()[0])
        self.assertNotIn("makes no system call", own.splitlines()[0])
        for i, words in enumerate(("THIS CHECK CAN'T SEE WHETHER SOMETHING IS MISSING THERE", "comes back at all is part of the assumption", "System calls can fail", "What Linux does is not checked", "New memory from this function",
                                   "nothing about the value of `errno`", "may change: 32. The author chose this number"), 1):
            self.assertRegex(own, rf"\n  {i}\. .*{re.escape(words)}")
        for words in ("CONDITIONAL on g and strlen", "ASSUMED, NOT PROVED: strlen does what the contract Claim.Library.C.strlen in CertiFFI/Card/Entry/CallSafety/LibraryC.lean says, and makes no system call.", f"Called at instruction 1 of f. The kernel has compared these places and the address {G:#x}",
                      "SYSTEM CALLS. Say this in your answer, too, about g:", "strlen is assumed to make NO system call. For a statement with functions of both kinds nobody has shown", "neither in the function nor in strlen: no interrupt",
                      "whatever g answers within its description, and without an interruption in the code that was compared", "a signal in the code that was compared, this check shows nothing"):
            self.assertIn(words, said)
        self.assertNotRegex(said, r"\n  8\. |whether g makes system calls")
        one = dict(name="syscall", contract="", start=G, calls=[F], inner=[], jumps=[])
        for system in ((), ("syscall",)):
            text = "\n".join(joint.far_lines([one], [{"function": "syscall", "room": 0}], {("f", 0): stubs.Inside("syscall", G, False)}, {"f": (F, [0, RET])}, system))
            self.assertIn("Which system call it makes depends on its first argument", text)
            self.assertNotIn("Which system call", "\n".join(joint.far_lines([one | {"name": "g"}], [{"function": "g", "room": 0}], {("f", 0): stubs.Inside("g", G, False)}, {"f": (F, [0, RET])}, system)))
        # The key for return addresses, only if the program signs them.
        self.assertRegex("\n".join(joint.system_lines("g", 0, True)), r"\n  8\. .*signs return addresses")
        # The judge names a function that nobody described.
        self.assertIn("a function with system calls that nobody described", self.asked(*options, found=found | {"system": ["strlen"]})[0])

    def test_a_described_function_that_may_end_the_program(self):
        """What is said of a function that comes back must not stand beside the word that it may end the program."""
        options = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count")
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD | {"may_end": True}], "system": ["g"]}
        said, _ = self.asked(*options, found=found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        lines = said.splitlines()
        verdict = next(i for i, line in enumerate(lines) if "CONDITIONAL on g and strlen" in line)
        self.assertTrue(lines[verdict + 1].startswith("g MAY END THE PROGRAM instead of coming back. The statement doesn't say when."), lines[verdict + 1])
        self.assertIn("not what stands in memory there.", lines[verdict + 1])
        self.assertIn("The list of calls says nothing of such a run either", lines[verdict + 1])
        self.assertIn("Read `models`.", lines[verdict + 2])
        own = said[said.index("ASSUMED, NOT PROVED: g does what"):]
        self.assertIn("IF IT COMES BACK to its caller; then it also keeps the registers", own.splitlines()[0])
        self.assertRegex(own, r"\n  2\. That it comes back is NOT assumed\.")
        self.assertNotIn("comes back at all is part of the assumption", own)
        self.assertNotIn("The list of calls says nothing of such a run either", self.asked(*options, found=found | {"unlisted": ["g"]})[0])
        self.assertNotIn("MAY END THE PROGRAM", self.asked(*options, found=found | {"described": [TOLD]})[0])
        # A function without system calls can't end the program, and the judge must say yes or no for each.
        for wrong in ({"system": []}, {"described": [TOLD | {"may_end": None}]}, {"described": [{k: v for k, v in TOLD.items() if k != "may_end"}]}):
            self.assertIn("did not answer for everything", self.asked(*options, found=found | wrong)[0], wrong)

    def test_new_may_throw_and_the_program_goes_on(self):
        """`new` doesn't end the program. Every other allocator keeps its line, and with both there is one line for each."""
        one = {"may_end": True}
        new, own = "MAY THROW AN EXCEPTION instead of coming back, and the program can go on after that, also in this function. The statement doesn't say when.", "MAY END THE PROGRAM instead of coming back. The statement doesn't say when."
        for name in ("_Znwm", "_Znam"):
            lines = joint.end_lines([], {name: one, "xmalloc": one}, [])
            self.assertEqual(len(lines), 4)
            self.assertTrue(lines[0].startswith(f"{name} {new} If it does, nothing is said of that run after the call. "), lines[0])
            self.assertTrue(lines[2].startswith(f"xmalloc {own} If it does, nothing is said of that run after the call. "), lines[2])
            self.assertNotIn("END THE PROGRAM", "".join(lines[:2]))
            self.assertNotIn("EXCEPTION", "".join(lines[2:]))

    def test_an_allocator_that_may_end_the_program(self):
        who = "the function whose address stands at [x1]"
        one = {"function": who, "theorem": "gives_at_1", "registers": [1], "bits": [64], "align": 16, "zeros": False, "may_end": True}
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [], "inner": [], "jumps": []}], "system": [who], "gives": [who], "allocators": [one], "named": []}
        said, _ = self.asked(found=found)
        for line in ("The function whose address stands at [x1] MAY END THE PROGRAM instead of coming back.", f"its end would lie above 2^55), this assumes that {who} never comes back.", "IT NEVER ANSWERS NULL: assumed.",
                     "That it comes back is NOT assumed.", "is the address of the new block, never NULL", "the new block is a possible answer there"):
            self.assertIn(line, said)
        for line in ("It answers NULL, and no block is given out", "why an answer was NULL", "0 is NULL, everything else", "both answers are possible there"):
            self.assertNotIn(line, said)
        self.assertNotIn("MAY END THE PROGRAM", self.asked(found=found | {"allocators": [one | {"may_end": False}]})[0])
        self.assertIn("did not answer for everything", self.asked(found=found | {"allocators": [{k: v for k, v in one.items() if k != "may_end"}]})[0])

    def test_the_memory_of_the_library(self):
        """If an assumed function may change the memory of the C library, the claim covers only calls in which no area of the statement lies there (`AwayOr`). The answer says so once, and only then."""
        line = "An assumed function may change the memory of the C library. A call in which memory of an argument, a variable or the stack that the function uses shares a byte with ANY of that memory is not covered."
        short, own = "with ANY of that memory is not covered", "OWN MEMORY of g"
        found = {"rooms": [{"function": "g", "room": 32}], "errnoOf": [["g", "any"]]}
        def said(more, *options, described=TOLD, rooms=()):
            text, _ = self.asked("--joint", *options, "--assumed", "g", "--variable", "count", found=found | more | {"rooms": [*rooms, *found["rooms"]], "described": [described]})
            self.assertEqual(self.code, check.CONDITIONAL, text)
            return text
        strlen = {"options": ("--library", "strlen"), "rooms": [{"function": "strlen", "room": 512}]}
        # No `errno` in the statement, and no area that is written: neither the paragraph on `errno` nor AREAS MUST LIE APART is there. The contract alone brings the line, also beside a description by the author.
        for library in (True, False):
            text = said({}, *strlen["options"], described=TOLD | {"library": library}, rooms=strlen["rooms"])
            self.assertEqual((text.count(line), text.count(short), text.count(own), "MUST LIE APART" in text, "ERRNO." in text), (1, 1, int(library), False, False), text)
        # No contract: the description alone brings it, by the author or from the reviewed list like strtod. One that never changes this memory: nothing, also with `errno`.
        for more in ({}, {"function": "strtod", "reviewed": True}):
            self.assertEqual(joint.library_lines([], [TOLD | more], False), [line])
            self.assertEqual(joint.library_lines([], [TOLD | more | {"library": False}], False), [])
        self.assertNotIn(short, "\n".join([*joint.library_lines([], [TOLD | {"library": False}], True), *joint.errno_lines(True, {"g": "same"}, [])]))
        # With `errno` its paragraph says it, not both.
        text = said({"errno": True}, *strlen["options"], rooms=strlen["rooms"])
        self.assertEqual([text.count(x) for x in (short, line)], [1, 0])

    def test_errno(self):
        options = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count")
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "system": ["g"], "described": [TOLD]}
        silent = "The statement says nothing about the value of `errno` after the call."
        said, _ = self.asked(*options, found=found)
        self.assertIn(silent, said)
        self.assertNotIn("ERRNO.", said)
        for what, words in {"told": "g: its description says what `errno` is after the call (`models` above). If it says that `errno` stays as it was when the function succeeds, that is an assumption about THIS library",
                            "any": "g: it may leave any value in `errno`.", "same": "g: assumed is that it does not change `errno`"}.items():
            said, _ = self.asked(*options, found=found | {"errno": True, "errnoOf": [["g", what]]})
            self.assertEqual(self.code, check.CONDITIONAL, said)
            for part in (words, "ERRNO. The function may read and change `errno`. The statement holds for every value at the start that `allowed` permits, and says which values `errno` can have at the end", "Each thread has its own.",
                         "No assumed function gives its address." if what == "told" else "NOTHING IN THE STATEMENT SAYS WHERE IT LIES", "shares a byte with `errno` is not covered", "shares a byte with ANY of that memory is not covered either",
                         "strlen: the contract lets it change all memory of the C library, so afterwards `errno` may have any value.", "changes memory, `errno` too, is not covered"):
                self.assertIn(part, said)
            self.assertEqual("What it leaves in `errno` stands in its description, which the author wrote." in said, what == "told")
            self.assertEqual(silent in said, what != "told")
        for words in ("Where it lies comes from __errno_location, which is assumed to give its address.", "__errno_location: the contract says that it leaves `errno` alone."):
            self.assertIn(words, "\n".join(joint.errno_lines(True, {}, ["__errno_location"])))
        self.assertNotIn("ANY of that memory", "\n".join(joint.errno_lines(True, {"g": "same"}, [])))
        for errno in (True, False):
            self.assertEqual("the value of `errno` at the start among them" in check.leave_out_lines({"allowed": "fun c m => m.errno = 0#32"}, joint=True, errno=errno), errno)
            said, _ = self.asked(*options, found=found | {"errno": errno, "errnoOf": [["g", "told" if errno else "any"]]}, answer={"may_leave_out": {"allowed": "fun c m => m.errno = 0#32"}})
            self.assertIn("`allowed` gets first the arguments", said)
            self.assertEqual("the value of `errno` at the start among them" in said, errno)
        self.assertEqual(joint.errno_lines(False, {"g": "any"}, []), [])
        for wrong in ([], [["strlen", "any"]], [["g", "any"], ["h", "any"]]):
            self.assertIn("did not say for each described function what it does to `errno`", self.asked(*options, found=found | {"errnoOf": wrong})[0])
        for name in ("__errno_location", "___errno_location"):
            self.assertIn("give --library __errno_location", self.asked("--joint", "--library", "strlen", "--assumed", name, "--variable", "count")[0])
        one = check.area_lines({"stack": True, "tables": False, "meet": [], "areas": [{"name": "x0", "writes": False}, {"name": "the 4 bytes of `errno`", "writes": True}]})
        self.assertIn("(the stack that the function uses and the 4 bytes of `errno`) shares a byte with another area", one[0])

    def test_the_place_of_errno_as_a_function_of_the_same_file(self):
        """musl calls its own __errno_location. Only this contract is open for a function of the file itself, if Linux may load it at any address."""
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "errno": True}
        options = ("--joint", "--library", "strlen", "--library", "g", "--variable", "count")
        with mock.patch.object(stubs, "OWN", ("g",)), mock.patch.object(joint, "CONTRACTS", joint.CONTRACTS | {"g": "errnoLocation"}):
            said, judge = self.asked(*options, found=found)
            self.assertEqual(self.code, check.CONDITIONAL, said)
            facts, = [json.loads(str(x)[6:]) for x in judge if str(x).startswith("joint:")]
            self.assertIn({"name": "g", "contract": "errnoLocation", "start": G, "calls": [F + 4], "inner": [], "jumps": []}, facts["far"])
            for words in ("ASSUMED, NOT PROVED: g does what the contract Claim.Library.C.errnoLocation", "At this address the program file has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code.",
                          "The code of g stands in this file. This check has only searched it, and what it calls, for a system call."):
                self.assertIn(words, said)
            data = file()
            said, _ = self.asked(*options, found=found, data=data[:G] + struct.pack("<I", 0xD4000001) + data[G + 4:])
            self.assertIn("assumes that g makes no system call, but a plain look at its code finds one", said)
            self.assertNotIn("Describe it with", said)
        said, judge = self.asked(*options, found=found)              # Any other function of the file itself.
        self.assertIsNone(judge, said)

    def test_a_described_function_that_is_said_to_make_none(self):
        options, found = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD]}
        def with_g(word):
            data = file()
            return data[:G] + struct.pack("<I", word) + data[G + 4:]
        said, _ = self.asked(*options, found=found)
        self.assertNotIn("Nobody has looked whether g makes system calls", said)
        said, _ = self.asked(*options, found=found, data=with_g(0xD4000001))
        self.assertRegex(said, r"assumes that g makes no system call, but a plain look at its code finds one: instruction 0 of g\. That is refused also if no covered call comes to that place\. Describe it with `outside := \.system \.none`")
        self.assertIsNone(self.code)
        said, _ = self.asked(*options, found=found | {"system": ["g"]}, data=with_g(0xD4000001))
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertIn("The code of g stands in this file. This check has not looked at it.", said)
        (self.dir / "q.so").write_bytes(with_g(0xD4000001))
        self.assertEqual(joint.seen_calls(self.dir / "q.so", "f", True), (["instruction 0 of g"], False))       # Through the call, and strlen is in another library.
        said, _ = self.asked(*options, found=found, data=with_g(0xD63F0020))              # blr x1: the look can't follow it.
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertIn("The search for system calls in g could not follow every call or jump. If g makes one, this result is not about your program", said)
        self.assertNotIn("Nobody has looked whether g", said)

    def test_registers_that_a_described_function_keeps_besides(self):
        """`keeps` in the statement: a line of its own, and a look at the code of the function. See test_kept.py for the look itself."""
        options, rooms = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}]
        def asked(keeps, *words, **more):
            return self.asked(*options, data=file(g=words), found={"rooms": rooms, "described": [TOLD | {"keeps": keeps} | more]})[0]
        said = asked([2, 9], 0xAA0103E0, RET)              # mov x0, x1
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertIn("ASSUMED, NOT PROVED: g leaves x2, x9 unchanged. The calling convention doesn't ask that.\n  A PLAIN LOOK, which proves nothing: this check has read all 2 instructions of g, ", said)
        self.assertNotIn(" unchanged. The calling convention", asked([], 0xAA0103E0, RET))
        self.assertIn("g jumps through a register at instruction 1; it was not checked that every target lies inside g.", asked([2], 0xAA0103E0, 0xD61F0020))
        for keeps, words, why in (([0, 2], (0xAA0103E0, RET), r"\(`keeps`\)\. A plain look at g speaks against it or can't tell: instruction 0 \(0xaa0103e0\) writes x0\."), ([16], (RET,), "only x0 to x15"),
                                  ([2], (0xC8007C43, RET), "can't read it"), ([2], (0xD4000001, RET), "can't read it")):
            with self.subTest(why):
                said = asked(keeps, *words)
                self.assertRegex(said, "NOT CHECKED: the statement assumes that g leaves .*" + why)
                self.assertIsNone(self.code)
        strlen = dict(rooms=[rooms[0]], described=[TOLD | {"function": "strlen", "keeps": [9]}])
        with mock.patch.object(joint, "CONTRACTS", {}):                                          # The call goes to a stub: its code stands in another file.
            said, _ = self.asked("--joint", "--callee", "g", "--assumed", "strlen", "--variable", "count", found=strlen)
        self.assertIn("NOT CHECKED: the statement assumes that strlen leaves x9 unchanged (`keeps`). A plain look at strlen speaks against it or can't tell: its code does not stand in this file under this name: the call goes to a stub, or the code is chosen when the program starts.", said)
        for one in [{k: v for k, v in TOLD.items() if k != left_out} for left_out in ("keeps", "format", "saved", "shared", "lends")] + [TOLD | {"saved": 3}, TOLD | {"shared": {"file": "Debug", "says": "a", "model": "b", "adds": [["room", "512"]]}}]:          # `saved` is only for a reviewed function with a `va_list`.
            self.assertIn("did not answer for everything", self.asked(*options, found={"rooms": rooms, "described": [one]})[0])
        with self.assertRaisesRegex(SystemExit, "it is not given with --assumed and called by its name"):         # Behind a pointer or a variable. The judge refuses it, too.
            joint.kept_lines([TOLD | {"function": "the function whose address stands in x1", "keeps": [2]}], [], {}, b"")

    def test_functions_that_no_description_fits(self):
        for name, why in (("execve", "does not come back"), ("_exit", "does not come back"), ("__stack_chk_fail", "does not come back"), ("__assert_fail", "does not come back"), ("fork@plt", "come back twice"), ("_setjmp", "come back twice"),
                          ("__libc_fork", "come back twice"), ("daemon", "come back twice"), ("errx", "does not come back"), ("dlclose", "which memory the program has"), ("pthread_create@GLIBC_2.34", "second thread"), ("mmap64", "which memory the program has"), ("munmap", "which memory"), ("malloc", "hands out a new block .*give --library malloc"), ("realloc", "makes a block of memory larger or smaller.*give --library realloc"), ("reallocarray", "makes a block of memory larger or smaller.*give --library reallocarray"), ("strdup", "hands out or takes back blocks"),
                          ("__libc_free", "takes back a block .*give --library free"), ("_ZdlPvm", "hands out or takes back blocks")):
            with self.assertRaisesRegex(SystemExit, f"--assumed {re.escape(name)}: .*{why}.*Only the name was looked at, not the code"):
                joint.refuse_unfit([name])
        joint.refuse_unfit(["read", "write", "epoll_ctl", "nanosleep", "nice", "execute_query", "free_list_size", "my_exit", "exit_code", "getpid", "freeze", "syscall", "error_count", "dlopen"])
        self.refused("--assumed fork: it can come back twice", *OPTIONS, "--assumed", "fork")

    def test_a_called_function_without_a_theorem_of_its_own(self):
        kind = lambda judge: [str(x) for x in judge if str(x).startswith("g:")][0].split(":", 4)[4]
        self.assertEqual(kind(self.asked()[1]), "proved")
        said, judge = self.asked(without=[("g", "Proof"), ("g", "Example")])
        self.assertEqual((self.code, kind(judge)), (check.CONDITIONAL, "code"), said)
        # Half a proof, no steps, or no theorem of the function itself.
        for without in ([("g", "Proof")], [("g", "Example")], [("g", "Proof"), ("g", "Example"), ("g", "Paths")], [("f", "Proof"), ("f", "Example")]):
            self.refused(f"missing: .*{without[-1][0]}/{without[-1][1] if len(without) != 2 else 'Proof'}.lean", without=without)

    def test_joint_is_asked_for_or_needed(self):
        class Opts:
            joint, library, variable, never, constant, callee = False, [], [], ["__stack_chk_fail"], [], ["g"]
        self.assertEqual(joint.needed(Opts), "")
        for name, value in (("joint", True), ("library", ["strlen"]), ("variable", ["count"]), ("never", ["stop"]), ("constant", ["tab"])):
            with mock.patch.object(Opts, name, value):
                self.assertTrue(joint.needed(Opts), name)

    def test_functions_behind_pointers(self):
        blr, br, one = 0xD63F0000 | 9 << 5, 0xD61F0000 | 16 << 5, "the function whose address stands at [x0 + 8]"
        words = (blr, bl(TEXT + 4, G), blr, br)
        data = file(words)
        behind = {"function": one, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": [F + 12]}
        said, judge = self.asked("--joint", "--callee", "g", data=data, found={"rooms": [], "structs": [], "pointers": [behind], "described": [TOLD | {"function": behind["function"]}], "any_choice": True}, answer={"variables": []})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        given, = [x for x in judge if str(x).startswith("joint:")]
        self.assertEqual(json.loads(given[6:])["registers"], {"calls": [F, F + 8], "inner": [], "jumps": [F + 12]})
        for line in (f"CHECKED, CONDITIONAL on {one}, NOT A PASS", f"ASSUMED, NOT PROVED: {one} does what its description", "Reached at instruction 0 of f, instruction 3 of f (by a jump at its end).",
                     "This is a CONDITION ON THE CALLER", "must not lie in the compared code: neither in the function itself nor in a called function that is proved here", "It may change memory of the C library", "for every member of the type `Choice`, and for nothing else: Unit.", "free or malloc of glibc",
                     "Instruction 2 of f calls or jumps to an address in a register, and the statement names no assumed function for it."):
            self.assertIn(line, said)
        self.assertIn(f"X30. The function can end with a jump into {one}, also", said)
        # The same function, but it calls and does not end with a jump: then x30 is as before.
        quiet = file((blr, bl(TEXT + 4, G), blr, RET))
        said, _ = self.asked("--joint", "--callee", "g", data=quiet, found={"rooms": [], "structs": [], "pointers": [behind | {"jumps": []}], "described": [TOLD | {"function": behind["function"]}], "any_choice": True}, answer={"variables": []})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        self.assertNotIn("X30", said)
        said, _ = self.asked("--joint", "--callee", "g", data=data, found={"rooms": [], "structs": [], "pointers": [behind], "described": [TOLD | {"function": behind["function"]}], "any_choice": True, "system": [one]}, answer={"variables": []})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        for line in ("ASSUMED, NOT PROVED: The function whose address stands at [x0 + 8] does what its description", "IT MAY MAKE SYSTEM CALLS", "  If this address is 0, nothing is assumed: the proof had to show that no call goes there then, or `allowed` leaves it out.", "  The address must not lie in the compared code: neither in the function itself nor in a called function that is proved here. For a call with such an address this result says NOTHING.", "may change: 64. The author chose this number", "This is a CONDITION ON THE CALLER", "SYSTEM CALLS. Say this in your answer"):
            self.assertIn(line, said)
        for line in ("It makes no system call", "free or malloc of glibc", "functions of both kinds", "It may change memory of the C library"):
            self.assertNotIn(line, said)
        # Without --joint an older claim is asked for, and none has room for that in a file that is loaded at any address.
        self.assertRegex(self.asked("--callee", "g", data=data)[0], "instruction 0 of f calls a function or jumps through a register")
        # A place that the judge names and that is no such instruction.
        self.assertIn("did not answer for everything", self.asked("--joint", "--callee", "g", data=data, found={"rooms": [], "structs": [], "pointers": [behind | {"calls": [F + 4]}], "described": [TOLD | {"function": behind["function"]}]}, answer={"variables": []})[0])

    def test_pointers_into_the_compared_code(self):
        blr = 0xD63F0000 | 1 << 5
        data, options, played = file((blr, RET)), ("--joint", "--callee", "g"), {"rooms": [], "points": [{"place": "x1", "goes": G}], "lands": [G]}
        said, judge = self.asked(*options, data=data, found=played, answer={"variables": []})
        self.assertEqual(self.code, 0, said)
        given, = [x for x in judge if str(x).startswith("joint:")]
        given = json.loads(given[6:])
        self.assertEqual((given["loose"], given["guarded"], [x[0] for x in given["codes"]]), ([G], False, [F, G]))
        self.assertNotIn("must not lie in the compared code", said)        # Here the address MUST lie there: g is proved, not assumed.
        first, = [line for line in said.splitlines() if line.startswith("CHECKED")]
        self.assertIn("It holds only if the address of g stands in x1 at the call, and if the pages of g are not guarded: see the conditions below.", first)
        for line in (f"CONDITION ON THE CALLER: at the call, the address of g (the load address plus {G:#x}) stands in x1. For a call with any other pointer there this result says NOTHING.",
                     f"  instruction 0 of g (the load address plus {G:#x})", "An installed copy may be built in another way.", "mprotect with PROT_BTI", "The list does not say that a run comes to each of these places.",
                     "the theorems of the library about interrupted runs don't apply", "It may land at instruction 0 of g."):
            self.assertIn(line, said)
        self.assertNotIn("for it may make system calls: when it comes back", said)
        # With assumed functions that may make system calls, each of them is named, and only they.
        lines = lambda system: joint.own_code(played["points"], [G], {"f": (F, [blr, RET]), "g": (G, [RET])}, (), True, system)
        only, out = lines(["free", "log"])
        self.assertIn("if the page of each landing place is not guarded, at the call and after each call of free or log", only)
        self.assertEqual([line.split(", for it")[0] for line in out if "each of these pages that was not guarded at the call is still not guarded" in line], ["ASSUMED, NOT PROVED, of free", "ASSUMED, NOT PROVED, of log"])
        self.assertEqual(lines(()), joint.own_code(played["points"], [G], {"f": (F, [blr, RET]), "g": (G, [RET])}, (), True))
        # The whole way through check: first a function behind a pointer that may make system calls, then a call through x1 into g, which is compared.
        one = "the function whose address stands at [x0 + 8]"
        both = {"pointers": [{"function": one, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}], "described": [TOLD | {"function": one}], "any_choice": True}
        for system in ([one], []):
            told, _ = self.asked(*options, data=file((0xD63F0000 | 9 << 5, blr, RET)), found=played | both | {"system": system}, answer={"variables": []})
            self.assertEqual(self.code, check.CONDITIONAL, told)
            self.assertEqual(told.count(f"ASSUMED, NOT PROVED, of {one}, for it may make system calls: when it comes back, each of these pages that was not guarded at the call is still not guarded."), len(system))
            self.assertEqual(f"if the page of each landing place is not guarded, at the call and after each call of {one}: see the conditions below." in told, bool(system))
            self.assertEqual("if the pages of g are not guarded: see the conditions below." in told, not system)
        # What the judge may not leave out, and what it may not say.
        for wrong in ({"lands": []}, {"lands": [G + 2]}, {"lands": [G, 0x10]}, {"points": [{"place": "x1", "goes": G + 4}]}):
            self.assertIn("did not answer for everything", self.asked(*options, data=data, found=played | wrong, answer={"variables": []})[0])
        with mock.patch.object(shifted, "bti", return_value=True):
            self.refused("only a pointer can lead there. But this file asks Linux to guard its code pages", *options, data=data)
        self.refused("--callee g: f does not reach it, and no code that it reaches calls or jumps through a register", *options, data=file((ADD, RET)))
        with mock.patch.object(joint, "opened", return_value=ALL - {"lands"}):
            self.refused("--callee g: f does not reach it", *options, data=data)
        # Without the joint claim such a function is refused, as before.
        self.assertRegex(self.asked("--callee", "g", data=data)[0], "f does not reach it")

    def test_functions_that_call_themselves(self):
        jump = lambda at, to: bl(at, to) & 0x7fffffff
        played = dict(found={"rooms": []}, answer={"variables": []})
        said, judge = self.asked("--joint", data=file((ADD, bl(F + 4, F), RET)), **played)
        self.assertEqual(self.code, 0, said)
        self.assertIn("RECURSION: f, instruction 1, calls f. The proof covers every depth that the statement allows, and `stack` counts all levels together.", said)
        given, = [json.loads(x[6:]) for x in judge if str(x).startswith("joint:")]
        self.assertEqual([x[0] for x in given["codes"]], [F])
        # Two functions that call each other: both codes are compared.
        both = file((bl(F, G), RET), g=(bl(G, F), RET))
        said, judge = self.asked("--joint", "--callee", "g", data=both, **played)
        self.assertEqual(self.code, 0, said)
        self.assertIn("RECURSION: g, instruction 0, calls f, which reaches g.", said)
        given, = [json.loads(x[6:]) for x in judge if str(x).startswith("joint:")]
        self.assertEqual({x[0] for x in given["codes"]}, {F, G})
        self.refused("a call of g. The joint claim speaks of every function that is reached", "--joint", data=both)
        said, _ = self.asked("--joint", "--callee", "g", data=file((ADD, jump(F + 4, G)), g=(ADD, jump(G + 4, F))), **played)
        self.assertEqual(self.code, 0, said)
        self.assertIn("RECURSION: g, instruction 1, jumps to f, which reaches g.", said)
        # The first level ends with a jump into strlen, and so does each inner one: two ways to one place.
        stub = mock.Mock(at=LEN_STUB); stub.name = "strlen"
        with self.assertRaisesRegex(SystemExit, "f ends with a jump into strlen, and f can be reached in two ways: by a call, and by jumps alone"):
            joint.far({"f": (F, (bl(F, F), jump(F + 4, LEN_STUB)))}, {("f", 1): stub})
        self.assertNotIn("RECURSION", self.asked("--joint", data=file((ADD, RET)), **played)[0])
        # The older claims have no room for it.
        self.assertRegex(self.asked("--callee", "g", data=both)[0], "Recursion isn't supported")

    def test_what_is_said_about_pointers_into_the_file(self):
        self.assertEqual(joint.own_code([], [], {}, (), True), ("", []))
        codes = {"f": (0x1000, [0] * 8), "g": (0x2000, [0] * 2)}
        only, said = joint.own_code([{"place": "[x0 + 8]", "goes": 0x2000}, {"place": "x1", "goes": 0x3000}], [], codes, [mock.Mock(at=0x3000)], False)
        self.assertIn("if the address of g stands at [x0 + 8] at the call, and if the address of ", only)
        self.assertNotIn("guarded", only + "".join(said))
        self.assertIn("  In these lines [a] are the 8 bytes in memory at the address a.", said)
        only, said = joint.own_code([], [0x1014, 0x100c], codes, (), False)       # As a switch does it: into the middle of the function itself.
        self.assertIn(" It holds only if the pages of f are not guarded:", only)
        self.assertEqual(said[1:3], ["  instruction 3 of f (0x100c)", "  instruction 5 of f (0x1014)"])

    def test_only_plain_jumps_through_a_register(self):
        for word, plain in ((0xD63F0000, True), (0xD61F03C0, True), (0xD63F03E0, False), (0xD61F03E0, False), (0xD65F03C0, False), (0xD63F0800 | 31, False), (0xD71F0800, False), (0xD73F0801, False), (0xD69F03E0, False)):
            self.assertEqual(shifted.through_register(word), plain, hex(word))
            if not plain and word != RET:
                self.refused("calls a function or jumps through a register|has no name for an instruction", "--joint", "--callee", "g", data=file((word, bl(TEXT + 4, G), RET)))

    def test_arrays_of_structs(self):
        one = {"start": "x0", "size": 16, "align": 8, "fields": [[0, [8, [1, []]]], [8, [4, [2, [[0, 3], [7, 7]]]]]], "written": False, "count": "the number in x1", "whole": [1], "ends": False, "texts": [0], "gone": False}
        said = "\n".join(joint.struct_lines([one]))
        for words in ("The layout of the struct (size, places of the fields) is written by the author of the proof. Nobody has compared it with the C type.", "one struct has 16 bytes and is aligned to 8. The function only reads them.",
                      "offset 0: 8 bytes\n", "offset 8: 2 times 4 bytes, covered only with the values 0 to 3 or 7", "all 64 bits of x1", "A struct with a NULL pointer there is NOT covered."):
            self.assertIn(words, said)
        self.assertNotIn("end entry", said)
        said = "\n".join(joint.struct_lines([one | {"whole": [], "ends": True, "texts": [], "gone": True, "written": True}]))
        for words in ("The caller owes this end entry", "does not say what stands in this array afterwards", "may change"):
            self.assertIn(words, said)
        self.assertNotIn("64 bits", said)
        self.assertEqual(joint.struct_lines([]), [])
        self.assertNotIn("BUFFER", said)

    def test_buffers_behind_structs(self):
        """Which field is the address, which the length, and which structs have a buffer: all three stand in the answer, for nobody has compared them with the C type."""
        one = {"start": "x0", "size": 16, "align": 8, "fields": [], "written": False, "count": "the number in x1", "whole": [], "ends": False, "texts": [], "gone": False}
        each, some = {"pointer": 0, "count": 8, "size": 4, "only": None}, {"pointer": 0, "count": 8, "size": 8, "only": [12, [4, [[0, 0], [3, 5]]]]}
        said = "\n".join(joint.struct_lines([one | {"buffers": [each]}]))
        for words in ("A BUFFER behind each struct: the 8 bytes at offset 0 are its address, the 4 bytes at offset 8 are its length.\n", "COUNTS BYTES, not elements, and is read WITHOUT A SIGN", "asks for 4,294,967,295 readable bytes",
                      "If the length is 0, nothing is asked of the address", "If it isn't 0, NULL is NOT covered", "a call in which a buffer touches such memory is not covered", "Two buffers may overlap each other"):
            self.assertEqual(said.count(words), 1, words)
        self.assertNotRegex(said, "ANOTHER VALUE|end entry")
        said = "\n".join(joint.struct_lines([one | {"ends": True, "buffers": [some, each | {"pointer": 24, "count": 32, "size": 1}]}]))
        for words in ("A BUFFER behind each struct whose 4 bytes at offset 12 hold 0 or 3 to 5: the 8 bytes at offset 0 are its address, the 8 bytes at offset 8 are its length. The end entry has none.", "asks for 18,446,744,073,709,551,615 readable bytes",
                      "the 8 bytes at offset 24 are its address, the 1 byte at offset 32 is its length.", "asks for 255 readable bytes", "A STRUCT WITH ANOTHER VALUE there: this result knows no buffer and asks nothing of its address.", "this address adds nothing to that"):
            self.assertEqual(said.count(words), 1, words)
        found = {"never": [], "empty": ["x0"], "buffers": ["the pointer at offset 0 of a struct of the array at x0"]}
        self.assertEqual(check.null_lines(found), ["NULL: A call in which x0 is NULL (0) is covered at most if that array has no elements. A call in which the pointer at offset 0 of a struct of the array at x0 is NULL (0) is covered only if that struct has no buffer there, "
                                                   "or one of 0 bytes. The statement does not say what the function does then. Say it in your answer, too."])

    def test_blocks_that_the_caller_hands_over(self):
        who, block = "the function whose address stands in x1", lambda place, size=0: {"place": place, "size": size}
        takes = {"function": who, "argument": 0}
        said = "\n".join(joint.handed_lines([block("[x0 + 8]")], takes))
        for words in (f"If the pointer at [x0 + 8] is not NULL, it points to the start of a block that came from the allocator to which {who} belongs", "nobody has given back yet", "this check can't see where a pointer comes from",
                      "at the end exactly the blocks are gone that `gone` in the statement names", "THE HEAP IS IN ORDER when the function is called: assumed.", "is still the caller's", "NOT SAID: anything about the bytes of a block that is gone",
                      f"ASSUMED, NOT PROVED: {who} comes back, and it takes back exactly the block to which its argument x0 points. With NULL it takes nothing.", "a log or a counter elsewhere", "If a pointer on the way there is NULL, there is no such block.",
                      "Points 1 and 5 above are not said of the block that it takes back", "All other memory of the program stays as its description says."):
            self.assertIn(words, said)
        for words in ("at least", "same block", "wholly inside", "shows no call"):
            self.assertNotIn(words, said)
        said = "\n".join(joint.handed_lines([block("x0")], takes, ends=True))        # It may end the program: that it comes back is not assumed.
        self.assertIn(f"ASSUMED, NOT PROVED: if {who} comes back, it has taken back exactly the block to which its argument x0 points. With NULL it takes nothing.", said)
        self.assertNotIn(f"{who} comes back, and", said)
        said = "\n".join(joint.handed_lines([block("x0", 16), block("[x0 + 8]")], takes, True))
        for words in ("If the pointer in x0 is not NULL", "at least 16 bytes. A call with a smaller block is not covered.", "No two of these pointers hand over the same block", "(NULL may stand there more than once)", "wholly inside the bytes named above", "shows no call in which"):
            self.assertIn(words, said)
        self.assertIn("stays as its contract says.", "\n".join(joint.handed_lines([block("x0")], {"function": "free", "argument": 0}, True, True)))
        said = "\n".join(joint.handed_lines([block("[x0 + 24]") | {"but": [["x0", 56]]}, block("[x0 + 8]") | {"but": []}], takes))
        for words in ("If the pointer at [x0 + 24] is not NULL and doesn't point to byte 56 of the struct at x0, it points to the start of a block", "If the pointer at [x0 + 8] is not NULL, it points", "If it points there, it hands over no block."):
            self.assertIn(words, said)
        said = "\n".join(joint.handed_lines([block("x0", 488), block("[x0 + 24]") | {"but": [["x0", 56]]}], takes))
        self.assertIn("No two of these pointers hand over the same block", said)                       # [x0 + 24] may point INTO the block of x0; then it hands over nothing.
        self.assertEqual(joint.handed_lines([], None), [])
        said = "\n".join(joint.handed_lines([block("x0")], {"function": "free", "argument": 0}, True, True, also=[{"function": "release", "argument": 1}]))
        for part in ("the allocator to which free and release belong", "free comes back, and it takes back exactly the block to which its argument x0 points", "release comes back, and it takes back exactly the block to which its argument x1 points",
                     "stays as its contract or description says.", "no call in which free or release really gets a block"):
            self.assertIn(part, said)

    def test_delete_by_its_two_names(self):
        for name in joint.DELETE:
            joint.refuse_unfit([name], delete=True)
            for own in ([name], [naming.Entry(name, 0x500)], [name + "@plt"]):        # Without `delete`, and as a name that a person chose.
                with self.assertRaisesRegex(SystemExit, "hands out or takes back blocks of memory"):
                    joint.refuse_unfit(own, delete=own != [name])
            self.assertIn("came from `new[]`, not from a plain `new`" if "Zda" in name else "came from a plain `new`, not from `new[]`", joint.delete_lines([name], {name: 0})[0])
            for takers in ({}, {name: 1}, {"free": 0}):
                with self.assertRaisesRegex(SystemExit, "takes back the block in x0"):
                    joint.delete_lines([name], takers)
        self.assertEqual(joint.delete_lines(["release", naming.Entry("_ZdlPv", 0x500)], {}), [])
        self.assertEqual(joint.mixed_up(["free", "_ZdlPv"]), " This check can't tell whether a block from `new` goes to free, or a block that isn't from `new` to _ZdlPv. In C++ both are faults.")
        self.assertIn("x1 is the size", joint.delete_lines(["_ZdlPvm"], {"_ZdlPvm": 0})[0])
        self.assertIn("x1 is the size", joint.delete_lines(["_ZdaPvm"], {"_ZdaPvm": 0})[0])
        self.assertEqual((joint.mixed_up(["free", "release"]), joint.mixed_up(["_ZdlPv", "_ZdlPvm"]), joint.mixed_up(["_ZdaPvm", "_ZdaPv"])), ("", "", ""))
        self.assertEqual(joint.mixed_up(["free", "_ZdaPv"]), " This check can't tell whether a block from `new[]` goes to free, or a block that isn't from `new[]` to _ZdaPv. In C++ both are faults.")
        self.assertEqual(joint.mixed_up(["_ZdlPv", "_ZdaPv"]), " This check can't tell whether a block from `new` goes to _ZdaPv, or a block from `new[]` to _ZdlPv. In C++ both are faults.")
        self.assertEqual(joint.mixed_up(["_ZdlPv", "free", "_ZdaPv"]), " This check can't tell whether a block from `new` goes to _ZdaPv or free, or a block from `new[]` to _ZdlPv or free. In C++ both are faults.")
        align, nothrow = "St11align_val_t", "RKSt9nothrow_t"
        for name in ("_Znwm", "_Znam", "_ZdlPv", "_ZdaPv", "_ZdlPvm", "_ZdaPvm"):
            for more in ("", align, nothrow, align + nothrow):
                for shown in (name + more, name + more + "@plt", name + more + "@GLIBCXX_3.4"):
                    if shown not in joint.DELETE | joint.NEW:
                        with self.subTest(shown), self.assertRaisesRegex(SystemExit, "hands out or takes back blocks of memory"):
                            joint.refuse_unfit([shown], delete=True)

    def test_a_pair_of_new_and_delete_that_does_not_fit(self):
        """The claim has one heap, so it can't see that a block from `new` goes to `delete[]` or `free`."""
        for one, other in (("_Znwm", "_ZdaPv"), ("_Znwm", "_ZdaPvm"), ("_Znam", "_ZdlPv"), ("_Znam", "_ZdlPvm"), ("_Znwm", "free"), ("_Znam", "free"), ("malloc", "_ZdlPv"), ("calloc", "_ZdaPv")):
            with self.subTest((one, other)):
                line, = joint.wrong_pairs([one], [other])
                self.assertIn(f"This check can't tell whether a block from {one} goes to {other}. In C++ that is a fault. ", line)
                self.assertIn("they do not all belong together", joint.one_heap([one, other]))
                said = "\n".join(joint.fresh_lines([one], {"function": other}, own={one: {"function": one, "theorem": "g", "align": 16, "zeros": False, "may_end": True}} if one in joint.NEW else None))
                self.assertIn("ONE HEAP: the claim treats", said)
                self.assertNotIn("ONE ALLOCATOR", said)
        for one, other in (("_Znwm", "_ZdlPv"), ("_Znwm", "_ZdlPvm"), ("_Znam", "_ZdaPv"), ("_Znam", "_ZdaPvm"), ("malloc", "free"), ("grow", "drop"), (naming.Entry("_Znwm", 0x500), "free")):
            with self.subTest((one, other)):
                self.assertEqual((joint.wrong_pairs([one], [other]), joint.one_heap([one, other])), ([], None))
        self.assertIn("In C++ that is a fault, unless release gives them back to `delete[]`.", joint.wrong_pairs(["_Znam"], ["release"])[0])
        self.assertIn("In C++ that is a fault, unless pool gets its blocks from `new`.", joint.wrong_pairs(["pool"], ["_ZdlPv"])[0])
        self.assertEqual(len(joint.wrong_pairs(["_Znwm", "_Znam", "_Znwm"], ["_ZdlPv", "_ZdaPv"])), 2)
        # Plain `new` is aligned for an object of exactly the size, `new[]` also for each smaller one ([basic.stc.dynamic.allocation]). So 24 bytes from plain `new` may begin at a multiple of 8.
        one = {"function": "_Znwm", "theorem": "g", "align": 16, "zeros": False, "may_end": True}
        for n in (16, 8):
            self.assertIn(f"  For a size that is not a multiple of {n} C++ promises less of _Znwm: only what an object of exactly that size needs. A multiple of {n} is assumed here for every size.", joint.fresh_lines(["_Znwm"], own={"_Znwm": one | {"align": n}}))
            self.assertIn(f"  For fewer than {n} bytes C++ promises less of _Znam: only what an object of that size or a smaller one needs. A multiple of {n} is assumed here for every size.",
                          joint.fresh_lines(["_Znam"], own={"_Znam": one | {"function": "_Znam", "align": n}}))
        self.assertNotIn("C++ promises less", "\n".join([*joint.fresh_lines(["_Znwm"], own={"_Znwm": one | {"align": 1}}), *joint.fresh_lines(["pool"], own={"pool": one | {"function": "pool"}}), *joint.fresh_lines(["malloc"])]))

    def test_new_of_cpp(self):
        """`new` never answers NULL, and a statement may not say that it does, nor that the block holds zeros, nor that it stands at a multiple of more than 16."""
        for name, called in joint.NEW.items():
            one = {"function": name, "theorem": "gives_" + name, "registers": [0], "bits": [64], "align": 16, "zeros": False, "may_end": True}
            joint.refuse_unfit([name], delete=True)
            for own in ([name], [naming.Entry(name, 0x500)], [name + "@plt"]):        # Without `delete`, and as a name that a person chose.
                with self.assertRaisesRegex(SystemExit, "hands out or takes back blocks of memory"):
                    joint.refuse_unfit(own, delete=own != [name])
            for right in (one, one | {"align": 1}, one | {"align": 8}):
                line, = joint.cpp_new_lines(["g", name], {name: right})
                self.assertIn("After the exception this function can still return, with another result and other changes in memory than the statement names. Or it is left without a return, and the exception goes on to its caller.", line)
                told = joint.own_new_lines(right | {"function": name}, 4096, False, [])
                self.assertIn(f"{name} DOES WHAT THE C++ STANDARD SAYS OF {joint.NEW[name]}. It is taken for that by its name alone.", told[0])
                self.assertNotIn("no standard stands behind it", "".join(told))
                self.assertTrue(any(x.startswith("  2. That it comes back is NOT assumed. If a call throws an exception") for x in told))
                self.assertIn("no standard stands behind it", joint.own_new_lines(right | {"function": "xmalloc"}, 4096, False, [])[0])
                for words in ("it can run inside this call and change memory, and the call still comes back; this result assumes that it changes nothing that the statement names.", f"{name} is {called} of C++, by its name.", "nobody has compared that with its code", "it throws an exception (std::bad_alloc)", "this result says nothing of such a call, also if this function or its caller catches the exception"):
                    self.assertIn(words, line)
            for wrong in ({"may_end": False}, {"zeros": True}, {"align": 32}, {"align": 24}, {"registers": [1]}, {"registers": [0, 1], "bits": [64, 64]}, {"bits": [32]}, {"moves": 0}):
                with self.subTest(wrong), self.assertRaisesRegex(SystemExit, "hands out a new block of x0 bytes and never answers NULL"):
                    joint.cpp_new_lines([name], {name: one | wrong})
            with self.assertRaisesRegex(SystemExit, "hands out a new block"):         # Described in another way.
                joint.cpp_new_lines([name], {})
        self.assertEqual(joint.cpp_new_lines(["fresh", naming.Entry("_Znwm", 0x500)], {}), [])

    def test_words_for_blocks_that_a_struct_or_a_number_names(self):
        """The entries of `handedFrom`. The numbers are those of the struct of a table at x1, and of an array of structs whose number the call decides."""
        takes = {"function": "free", "argument": 0}
        number = lambda offset, size: {"struct": "x1", "place": f"[x1 + {offset}]", "size": size}
        large = {"when": {"number": number(11, 1), "above": 2}, "bytes": 8}
        hashed = {"kind": "computed", "place": "[x1 + 24]", "before": {"fixed": 0, "each": None, "more": [large]}, "size": {"fixed": 0, "each": {"times": 24, "power": True, "number": number(11, 1)}, "more": [large]}, "only": [{"number": number(10, 1), "clear": 6}]}
        values = {"kind": "computed", "place": "[x1 + 16]", "before": {"fixed": 0, "each": {"times": 8, "power": False, "number": number(12, 4)}, "more": []}, "size": {"fixed": 4, "each": {"times": 9, "power": False, "number": number(12, 4)}, "more": []}, "only": []}
        plain = {"kind": "at", "place": "x1", "size": 48}
        array = {"start": "[x0 + 88]", "size": 24, "count": "the number at [x0 + 80], 4 bytes"}
        lines = lambda *handed: "\n".join(joint.handed_lines([*handed], takes, structs=[array]))
        said = lines(hashed, values, plain)
        for words in ("The block that begins (8 if n is above 2) bytes before the address to which the pointer at [x1 + 24] leads, and has at least (24 * 2^n + (8 if n is above 2)) bytes", "n = the unsigned 1-byte number at [x1 + 11], m = the unsigned 1-byte number at [x1 + 10], each as it stands there at the call",
                      "This block is handed over only if bit 6 of m is clear. Otherwise the statement counts no block here, and the function may not give one back.", "NOT ABOUT CALLS in which this block would reach beyond address 2^55.", "NOT ABOUT CALLS with such a block in which (8 if n is above 2) is not smaller than that address.", "begins (8 * n) bytes before the address to which the pointer at [x1 + 16] leads, and has at least (4 + 9 * n) bytes",
                      "n = the unsigned 4-byte number at [x1 + 12]", "If the pointer in x1 is not NULL", "at least 48 bytes", "No two of ALL these blocks begin at the same address", "wholly inside the bytes named above", "shows one call in which there is such a block. It does not show that the function gives it back in that call"):
            self.assertIn(words, said)
        said = lines({"kind": "computed", "place": "x2", "before": {"fixed": 0, "each": None, "more": []}, "size": {"fixed": 24, "each": None, "more": []}, "only": []})
        self.assertIn("The block that begins where the pointer in x2 leads, and has at least (24) bytes", said)
        self.assertIn("No block is handed over if that pointer is NULL.", said)
        for words in ("handed over only if", "2^55", "NOT ABOUT CALLS with", "isn't there", "No two of", "Bit 0"):
            self.assertNotIn(words, said)
        said = lines({"kind": "array", "array": 0}, {"kind": "each", "array": 0, "offset": 8})
        for words in ("The array of structs at [x0 + 88] is itself a block, unless its address is NULL", "at least 24 bytes for each struct of this array (the number at [x0 + 80], 4 bytes)", "In EACH struct of the array at [x0 + 88]", "if the pointer at offset 8 is not NULL",
                      "The statement does not say how large such a block is. So the function may not read or write it", "not two that different structs of one array name", "This holds with 0 structs, too: if the address is not NULL, there must be such a block.", "A call in which two do is not covered.", "wholly inside the bytes named above"):
            self.assertIn(words, said)
        said = lines({"kind": "each", "array": 0, "offset": 8})
        self.assertIn("No two of ALL these blocks", said)                                             # One entry, many blocks
        self.assertNotIn("wholly inside", said)                                                       # Of these blocks no byte is named
        self.assertNotIn("shows one call", lines(plain))
        self.assertNotIn("does not say how large", lines(plain))
        self.assertIn("does not say how large such a block is", lines(plain | {"size": 0}))
        said = lines(hashed | {"only": [{"number": number(10, 1), "clear": 6}, {"number": number(12, 4), "above": 0}]})
        self.assertIn("handed over only if bit 6 of m is clear and k is above 0. Otherwise", said)     # Two conditions, one sentence
        with self.assertRaisesRegex(SystemExit, "no words for blocks of the kind tree"):
            lines({"kind": "tree", "list": 0})

    def test_a_changed_block_and_a_block_that_a_number_names_in_one_answer(self):
        """`described` and `handed` come from two parts of the judge. One answer must have the lines of both."""
        entry = {"kind": "computed", "place": "[x0 + 8]", "before": {"fixed": 0, "each": None, "more": []}, "size": {"fixed": 8, "each": None, "more": []}, "only": []}
        found = {"rooms": [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}], "described": [TOLD | {"memory": [["update", "8 bytes at x0"]]}], "system": ["g"], "takes": {"function": "g", "argument": 0}, "handed": [entry]}
        said, _ = self.asked("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count", found=found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        for words in ("THE DESCRIPTION of g: it reads and may change 8 bytes at x0. xN is the register at the call of g", "What g leaves in the memory that it changes", "The block that begins where the pointer at [x0 + 8] leads, and has at least"):
            self.assertEqual(said.count(words), 1, (words, said))

    def test_words_for_free(self):
        said = joint.free_lines("free", 512, True)
        self.assertEqual([x[:5] for x in said[1:]], [f"  {n}. " for n in range(1, 9)])
        self.assertEqual(len(said), len(joint.system_lines("free", 512, True)))
        for words in ("NOT PROVED: free does what the claim says of `free`", "takes back exactly the block whose address is in x0", "IT MAY MAKE SYSTEM CALLS", "ends the program", "may change: 512"):
            self.assertIn(words, "\n".join(said))
        self.assertNotIn("The author of the proof wrote this description", "\n".join(said))
        with self.assertRaisesRegex(SystemExit, "give --library free"):
            joint.refuse_unfit(["free@plt"])
        with self.assertRaisesRegex(SystemExit, "it makes a block of memory larger or smaller.*give --library realloc"):
            joint.refuse_unfit(["realloc"])
        with self.assertRaisesRegex(SystemExit, "it makes a block of memory larger or smaller.*give --library reallocarray"):
            joint.refuse_unfit(["reallocarray"])
        with self.assertRaisesRegex(SystemExit, "not opened yet"):
            joint.refuse_unfit(["posix_memalign"])

    def test_words_for_a_function_that_deals_with_blocks(self):
        options, rooms = ("--joint", "--library", "strlen", "--assumed", "g", "--variable", "count"), [{"function": "strlen", "room": 512}, {"function": "g", "room": 32}]
        asked = lambda deals, **more: self.asked(*options, found={"rooms": rooms, "system": ["g"], "described": [TOLD | {"deals": deals}]} | more)[0]
        said = asked({"takes": ["x0", "[x1 + 8]"], "align": 16})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        for words in ("g MAY TAKE BACK a block whose address stands in x0 or in [x1 + 8] when it is called, and no other block", "(here it hands over none)", "as far as it could be read at the call", "no block, array or variable that the description lets g change",
                      "g MAY HAND OUT NEW BLOCKS", "is not 0 and a multiple of 16.", "A model that names a fixed address is wrong", "THE NEW MEMORY IS THERE AT ONCE", "for every permitted call it allows an answer without a new block", "nobody has checked", "Example.told_g",
                      "hands out a new block or, if the model never gives one, takes one back", "`both_told` says that in such a call", "THE HEAP IS IN ORDER", "the blocks that it takes back or hands out (see BLOCKS)", "nor with a block that is given out"):
            self.assertIn(words, said)
        self.assertNotIn("New memory from this function can't be used by this proof", said)
        said = asked({"takes": [], "align": 1})
        self.assertIn("g takes back no block.", said)
        self.assertNotRegex(said, "MAY TAKE BACK|a multiple of 1[.,]")
        said = asked({"takes": ["x0"], "align": 8}, handed=[{"place": "x0", "size": 4}])
        for words in ("hands over (named below) or was handed out during this call", "BLOCKS THAT THE CALLER HANDS OVER", "it takes back what its model says, see BLOCKS OF MEMORY above"):
            self.assertIn(words, said)
        self.assertEqual(said.count("THE HEAP IS IN ORDER"), 1)
        self.assertNotIn("really gets a block", said)
        self.assertIn("g COMES BACK FROM EVERY SUCH CALL: assumed. If the real g ends the program when no memory is left, this result says nothing about such a run", said)
        self.assertNotIn("ONE HEAP", said)
        self.assertIn("also those for which it names no value", said)
        lines = said.splitlines()       # Directly under the verdict.
        self.assertTrue(lines[next(i for i, line in enumerate(lines) if line.startswith("CHECKED, CONDITIONAL")) + 1].startswith("g HANDS OUT OR TAKES BACK BLOCKS OF MEMORY by the author's own description, and comes back from every such call"))
        # Without it nothing of this is said, and an answer that doesn't fit together is never passed over.
        self.assertNotRegex(asked(None), "BLOCKS OF MEMORY|told_g|see BLOCKS|ONE HEAP|COMES BACK FROM EVERY|TAKES BACK BLOCKS")
        # What can still be used: one sentence for EVERY function of this kind, whether it may take a block or not, and the shorter one only for the others.
        new, before = "  5. ASSUMED: After the call everything can still be used that did not belong to the library before it, but for the blocks that it took.", "Assumed is that memory which could be used before can still be used."
        for takes in ([], ["x0"], ["x0", "[x1 + 8]"]):
            said = asked({"takes": takes, "align": 8})
            self.assertEqual((said.count(new), said.count(before)), (1, 0), takes)
        self.assertEqual((asked(None).count(new), asked(None).count(before)), (0, 1))
        for more in ({"system": []}, {"handed": [{"place": "x0", "size": 4}]}):
            self.assertRegex(asked({"takes": [], "align": 1}, **more), "NOT CHECKED: the judging program")

    def test_words_for_a_list_of_calls_beside_functions_that_deal_with_blocks(self):
        self.assertEqual(joint.dealers_in_list(["grow"], []), [])
        self.assertEqual(joint.dealers_in_list([], ["warn"]), [])
        self.assertEqual(joint.dealers_in_list(["grow", "drop", "grow"], ["warn"]), [
            f"The list of calls doesn't say when {who} was called between them, nor what it answered. If the end or a listed call depends on such an answer, `value` can only allow each of the possible ends. If {who} can fail, a function that always ends as if it had failed can then meet the same statement." for who in ("grow", "drop")])
        # malloc in the list, and a helper that isn't: both lines stand there.
        self.assertIn("THE LIST OF CALLS names malloc.", joint.replies_lines(["malloc"], ["grow"], ["malloc", "grow"])[0])
        self.assertEqual(len(joint.dealers_in_list(["grow"], ["malloc"])), 1)
        self.assertEqual(joint.unlisted_words(["warn"], []), "The list `listed` in the header could say it.")
        self.assertEqual(joint.unlisted_words(["grow"], ["grow"]), "The list `listed` in the header can't name grow yet, for its description deals with blocks.")
        self.assertEqual(joint.unlisted_words(["grow", "drop"], ["grow", "drop"]), "The list `listed` in the header can't name grow and drop yet, for their descriptions deal with blocks.")
        self.assertEqual(joint.unlisted_words(["warn", "grow"], ["grow"]),
                         "The list `listed` in the header could say it of the others. The list `listed` in the header can't name grow yet, for its description deals with blocks.")

    def test_words_for_several_functions_that_deal_with_blocks(self):
        one = lambda who, *places: {"function": who, "deals": {"takes": [*places], "align": 8}}
        a, b, free = one("a", "x0"), one("b"), {"function": "free", "argument": 0}
        said = "\n".join(joint.dealing_lines([a, b], "f", (), {"a": 2}, ["malloc"], free))
        for words in ("was handed out during this call of f by a, b or malloc.", "ONE HEAP: the statement knows only one. ASSUMED, and nobody has checked it: a, b, malloc and free belong to the same allocator",
                      "a COMES BACK FROM EVERY SUCH CALL", "b COMES BACK FROM EVERY SUCH CALL", "b takes back no block.", "Example.told_a,", "Example.told_b,", "at 1 of 2 places where a is called", "at 1 of 1 place where b is called"):
            self.assertIn(words, said)
        self.assertNotIn("WHAT IS LEFT", said)          # fresh_lines says it for malloc.
        said = "\n".join(joint.dealing_lines([a, one("c", "[x1 + 8]")], "f"))
        self.assertEqual([said.count(x) for x in ("WHAT IS LEFT", "THE HEAP IS IN ORDER", "ONE HEAP")], [1, 1, 1])
        self.assertIn("by a or c.", said)
        # A block that the caller hands over may go back to each of them, and all are named.
        block = [{"place": "x0", "size": 16}]
        said = "\n".join(joint.handed_lines(block, free, True, True, dealers=["a", "c"]))
        for words in ("came from the allocator to which free, a and c belong,", "free comes back, and it takes back exactly the block to which its argument x0 points", "a comes back, and it takes back what its model says", "c comes back, and it takes back what its model says",
                      "shows no call in which free really gets a block", "stays as its contract or description says."):
            self.assertIn(words, said)
        # One that may end the program: nothing says that it comes back, or that the model has an answer without a new block; of the other one both are said.
        said = "\n".join(joint.dealing_lines([a | {"may_end": True}, b], "f"))
        for words in ("a MAY END THE PROGRAM instead of coming back, see above.", "b COMES BACK FROM EVERY SUCH CALL", "If none is, a is assumed never to say that no memory is left: then it doesn't come back.", "says that in such a call this answer is possible, in one memory",
                      "for a may end the program there. The example shows this at 1 of 1 place where a is called", "Whether b really answers so when no memory is left"):
            self.assertIn(words, said)
        self.assertNotRegex(said, "a COMES BACK|Whether a really")
        self.assertEqual([said.count(x) for x in ("both answers are possible", "it allows an answer without a new block")], [1, 1])
        said = "\n".join(joint.handed_lines(block, None, dealers=["a", "b"], quits=["a", "malloc"]))
        for words in ("if a comes back, it has taken back what its model says", "b comes back, and it takes back what its model says"):
            self.assertIn(words, said)
        self.assertNotIn("a comes back, and it takes", said)
        said = "\n".join(joint.handed_lines(block, None, dealers=["a"]))
        self.assertIn("came from the allocator to which a belongs,", said)
        self.assertNotIn("its argument", said)

    def test_words_for_new_blocks(self):
        for who, size in (("malloc", "x0 says"), ("calloc", "x0 times x1 says")):
            said = joint.new_lines(who, 512, True)
            self.assertEqual([x[:5] for x in said[1:]], [f"  {n}. " for n in range(1, 9)])
            self.assertEqual(len(said), len(joint.system_lines(who, 512, True)))
            for words in (f"NOT PROVED: {who} does what the claim says of `{who}`", "it answers NULL, and no block is given out", f"at least as many bytes as {size}", "IT MAY MAKE SYSTEM CALLS", "It can answer NULL", "may change: 512"):
                self.assertIn(words, "\n".join(said))
            for words in ("The author of the proof wrote this description", "New memory from this function can't be used"):
                self.assertNotIn(words, "\n".join(said))
        self.assertEqual(joint.fresh_lines([]), [])
        said = "\n".join(joint.fresh_lines(["malloc"], None, {"malloc": 3}))
        for words in ("NEW MEMORY, from malloc.", "a new block doesn't reach beyond address 2^55. So an allocator that puts a tag into the top byte of its addresses is not covered.", "a multiple of 16", "is unknown", "THE NEW MEMORY IS THERE AT ONCE: assumed", "THE HEAP IS IN ORDER", "names exactly the new blocks that are still given out at the end", "Example.gives_malloc", "at 1 of 3 places where malloc is called"):
            self.assertIn(words, said)
        for words in ("holds zeros", "ONE ALLOCATOR"):
            self.assertNotIn(words, said)
        said = "\n".join(joint.fresh_lines(["malloc", "calloc"], {"function": "free", "argument": 0}, {"malloc": 1, "calloc": 1}))
        for words in ("holds zeros", "ONE ALLOCATOR: assumed is that malloc, calloc and free belong together", "Example.gives_calloc", "at 1 of 1 place where"):
            self.assertIn(words, said)

    def test_words_for_realloc_of_the_c_library(self):
        said = joint.realloc_lines("realloc", 4608, True)
        self.assertEqual([x[:5] for x in said[2:]], [f"  {n}. " for n in range(1, len(said) - 1)])
        self.assertEqual(said[2:][1], joint.system_lines("realloc", 4608, True)[2])
        for words in ("ASSUMED, NOT PROVED: realloc does what the claim says of `realloc` (`Known` and `Own.GoesOn` in ", "It gets the old block in x0 and the new number of bytes in x1. ",
                      "whose first bytes are the old ones, as many as the old block has, but no more than were asked for, as far as they could be read at the call, and then the old block is gone. Or it answers NULL, and then the old block is still there, unchanged. The new block may stand at the old address.",
                      "PROVED at each call: x1 is not 0, and x0 is NULL or the address of a block that is given out at that moment. realloc with size 0 is not covered, also not with NULL.",
                      "ASSUMED: After the call everything can still be used that did not belong to the library before it, but for the blocks that it took.", "`errno` may be another one after the call, also when it succeeds. The statement says nothing about it.", "may change: 4608"):
            self.assertIn(words, "\n".join(said))
        self.assertNotIn("The author of the proof wrote this description", "\n".join(said))
        new = "\n".join(joint.fresh_lines(["malloc", "realloc"], {"function": "free", "argument": 0}, {"malloc": 1, "realloc": 2}))
        grows = " That holds for a block from realloc, too, also if it stays where it was and only grows."
        for words in ("A block from realloc begins with the old bytes, as many as the old block has, but no more than were asked for, as far as they could be read at the call. What stands behind them is unknown.", "not the exception." + grows,
                      "ONE ALLOCATOR: assumed is that malloc, realloc and free belong together", "Example.gives_malloc", "Example.moves_realloc", "at 1 of 2 places where realloc is called"):
            self.assertIn(words, new)
        self.assertNotIn("Example.gives_realloc", new)
        self.assertNotIn(grows, "\n".join(joint.fresh_lines(["malloc"], None, {"malloc": 1})))

    def test_words_for_lent_memory(self):
        pieces = [{"place": "the address in x0", "size": 24, "align": 8}, {"place": "the address in the 8 bytes at byte 16 of piece 0", "size": 16, "align": 1}]
        said = "\n".join(joint.lent_lines([TOLD | {"function": "find", "lends": pieces}], "size_of", ["find", "strlen"], {"find": 2}))
        for words in ("PIECE 0: 24 bytes from the address in x0 on, a multiple of 8. x0 is the answer of this call. If it is 0, nothing is lent.",
                      "PIECE 1: 16 bytes from the address in the 8 bytes at byte 16 of piece 0 on. If that address is 0, or that piece is not there, this one is not there either.",
                      "IT WAS THERE ALREADY BEFORE size_of WAS CALLED, AND IT IS NO BLOCK THAT size_of HAS GIVEN BACK BEFORE.",
                      "NOT COVERED: a call of size_of in which find makes or moves this memory, for example because it sets up its table at the first use, or adds what it does not find. The result says nothing about such a call.",
                      "WHAT STANDS IN IT nobody promises.", "NO LATER CALL CHANGES OR FREES IT: assumed of every function that size_of calls after find", "The assumed functions that size_of calls: find and strlen.",
                      "Look at each of them, and say it in your answer.", "at 1 of 2 places where find is called"):
            self.assertIn(words, said)
        self.assertEqual(joint.lent_lines([TOLD | {"lends": []}], "size_of"), [])

    def test_words_for_reallocarray_of_the_c_library(self):
        said, plain = "\n".join(joint.realloc_lines("reallocarray", 4608, True, contract="reallocarray")), "\n".join(joint.realloc_lines("realloc", 4608, True))
        for words in ("ASSUMED, NOT PROVED: reallocarray does what the claim says of `reallocarray` (`Known` and `Own.GoesOn` in ", "It gets the old block in x0 and the new number of bytes as a product: x1 times x2. Either it answers",
                      "PROVED at each call: x1 times x2 is not 0, and x0 is NULL or the address of a block that is given out at that moment. reallocarray with size 0 is not covered, also not with NULL.",
                      "The product counts whole, also if it doesn't fit into 64 bits. No block can be that large, so then NULL is the only answer left."):
            self.assertIn(words, said)
            self.assertNotIn(words, plain)
        # What was read of it is not what was read of realloc, so each has its own sentence.
        self.assertIn("IT MAY MAKE SYSTEM CALLS. One reader, not the one who wrote it, has compared it with the machine code of reallocarray in glibc 2.39 (Ubuntu, 0f1905dc), but not with that of realloc, to which it jumps. For another library or version somebody has to look again.", said)
        self.assertNotIn(joint.READ_ONCE, said)
        self.assertIn(joint.READ_ONCE, plain)
        new = "\n".join(joint.fresh_lines(["reallocarray"], {"function": "free", "argument": 0}, {"reallocarray": 1}))
        for words in ("A block from reallocarray begins with the old bytes", " That holds for a block from reallocarray, too, also if it stays where it was and only grows.", "Example.moves_reallocarray"):
            self.assertIn(words, new)
        self.assertNotIn("Example.gives_reallocarray", new)
        self.assertEqual((joint.CONTRACTS["reallocarray"], "reallocarray" in joint.BLOCKS), ("reallocarray", True))

    def test_null_or_a_block(self):
        self.assertIn("does not say that NULL comes only when no memory was to be had", joint.several_line(["malloc"]))
        self.assertNotIn("NULL", joint.several_line([]))

    def test_an_allocator_of_the_programs_own(self):
        one = {"function": "pool_new", "theorem": "gives_pool_new", "registers": [1], "bits": [64], "align": 8, "zeros": False, "may_end": False}
        said = "\n".join(joint.own_new_lines(one, 64, True, ["16 bytes at x0", "the variable used, 8 bytes"]))
        for line in ("ASSUMED, NOT PROVED: pool_new IS AN ALLOCATOR OF THE PROGRAM'S OWN. The author of the proof says so", "no standard stands behind it", "It answers NULL, and no block is given out, or", "at least as many bytes as x1 (all 64 bits) says",
                     "1. Assumed is that all memory that could be read before the call is unchanged, but for what belongs to this function itself (see OWN MEMORY)", "SO IT CHANGES NOTHING THAT THE STATEMENT NAMES. Many allocators break this", "\n     - 16 bytes at x0\n     - the variable used, 8 bytes\n     Only these bytes", "2. EVERY CALL COMES BACK: assumed", "3. IT DOES THIS WHATEVER STANDS IN ITS OTHER ARGUMENTS: assumed",
                     "that x1 (all 64 bits) is not 0.", "6. It may change the memory of the C library", "that it may change: 64.", "signs return addresses"):
            self.assertIn(line, said)
        self.assertNotIn("product", said)
        self.assertIn("The statement names no memory.", "\n".join(joint.own_new_lines(one, 64, False, [])))
        said = "\n".join(joint.own_new_lines(one | {"registers": [1, 2], "bits": [32, 64]}, 64, False, []))
        self.assertIn("as many bytes as x1 (only the low 32 bits) times x2 (all 64 bits) says", said)
        self.assertIn("is not 0 and that the product fits into 32 bits.", said)
        self.assertIn("The list `listed` in the header could say what the function passes there.", said)
        self.assertIn("The list of calls names it, so `value` says what the function passes there", "\n".join(joint.own_new_lines(one | {"listed": True}, 64, False, [])))
        behind = one | {"function": "the function whose address stands at [x1]", "theorem": "gives_at_0"}
        self.assertTrue(joint.own_new_lines(behind, 64, False, [])[0].startswith("ASSUMED, NOT PROVED: The function whose address stands at [x1] IS AN ALLOCATOR"))
        new = lambda **more: "\n".join(joint.fresh_lines([behind["function"]], {"function": "pool_free", "argument": 1}, {behind["function"]: 2}, behind | more))
        for line in ("begins at a multiple of 8: assumed, the author chose this number", "What stands in a new block is unknown", "belong together", "by Example.gives_at_0:", "at 1 of 2 places"):
            self.assertIn(line, new())
        self.assertNotIn("multiple of 16", new())
        self.assertIn("Nothing is assumed about the alignment of the block", new(align=1))
        self.assertIn("A new block holds zeros: assumed", new(zeros=True))
        self.assertNotIn("unknown", new(zeros=True))
        self.assertIn("begins at a multiple of 16. For fewer than 16 bytes C promises less", "\n".join(joint.fresh_lines(["malloc"])))
        self.assertIn("contents. They belong to the caller then. `none` for", "\n".join(joint.fresh_lines(["malloc"])))
        with_exit = "\n".join(joint.fresh_lines(["malloc"], leaves=True))
        self.assertIn("contents. After a return they belong to the caller. At an exit the caller doesn't get them, see there. `none` for", with_exit)
        self.assertNotIn("They belong to the caller then", with_exit)

    def test_a_function_that_makes_a_block_larger_or_smaller(self):
        one = {"function": "pool_resize", "theorem": "moves_pool_resize", "registers": [2], "bits": [64], "align": 8, "zeros": False, "may_end": False, "moves": 1}
        lines = joint.own_moves_lines(one, 64, True, ["16 bytes at x0"])
        said = "\n".join(lines)
        for words in ("ASSUMED, NOT PROVED: pool_resize MAKES A BLOCK LARGER OR SMALLER, for an allocator of the program's own. The author of the proof says so", "no standard stands behind it", "It gets the old block in x1 and the new number of bytes in x2 (all 64 bits)",
                      "whose first bytes are the old ones, as many as the old block has, but no more than were asked for, as far as they could be read at the call, and then the old block is gone", "Or it answers NULL, and then the old block is still there, unchanged", "The new block may stand at the old address", "is unchanged, but for the old block, what belongs to this function itself (see OWN MEMORY)",
                      "\n     - 16 bytes at x0\n", "2. EVERY CALL COMES BACK: assumed", "3. IT DOES THIS WHATEVER STANDS IN ITS OTHER ARGUMENTS (all but x1 and x2): assumed", "for example on the OLD SIZE", "PROVED at each call: x2 (all 64 bits) is not 0, and the block in x1 is NULL or one that is given out at that moment.",
                      "The list `listed` in the header could say", "6. It may change the memory of the C library", "that it may change: 64.", "signs return addresses"):
            self.assertIn(words, said)
        self.assertEqual([line[:5] for line in lines if line.startswith("  ") and line[2].isdigit()], [f"  {n}. " for n in range(1, 9)])
        self.assertIn("read it.", "\n".join(joint.own_moves_lines(one | {"listed": True}, 64, False, [])))
        self.assertIn("is not 0, the product fits into 32 bits, and the block in x0", "\n".join(joint.own_moves_lines(one | {"moves": 0, "registers": [1, 2], "bits": [64, 32]}, 64, False, [])))
        behind = one | {"function": "the function whose address stands at byte 8 of the struct at x1", "theorem": "moves_at_1"}
        self.assertTrue(joint.own_moves_lines(behind, 64, False, [])[0].startswith("ASSUMED, NOT PROVED: The function whose address stands at byte 8"))

    def test_what_can_still_be_used_after_a_function_that_moves_a_block(self):
        """The sentence that stands in the place of the old one, which would be too much here: the old block can't be used after an answer that is not NULL."""
        words = "After the call everything can still be used that did not belong to the library before it, but for the blocks that it took."
        old = "memory which could be used before can still be used"
        one = {"function": "pool_new", "theorem": "gives_pool_new", "registers": [1], "bits": [64], "align": 8, "zeros": False, "may_end": False}
        moves = "\n".join(joint.own_moves_lines(one | {"moves": 0}, 64, False, []))
        self.assertEqual((moves.count(words), moves.count(old)), (1, 0))
        self.assertIn("  5. ASSUMED: " + words + " The library is here the allocator, with its own memory. It takes the old block if its answer is not NULL, and no block if the answer is NULL.", moves)
        gives = "\n".join(joint.own_new_lines(one, 64, False, []))
        self.assertEqual((gives.count(words), gives.count(old)), (0, 1))

    def test_new_memory_beside_a_function_that_moves_a_block(self):
        give = {"function": "pool_new", "theorem": "gives_pool_new", "registers": [1], "bits": [64], "align": 8, "zeros": False, "may_end": False}
        move = {"function": "pool_resize", "theorem": "moves_pool_resize", "registers": [2], "bits": [64], "align": 16, "zeros": False, "may_end": False, "moves": 1}
        said = "\n".join(joint.fresh_lines(["pool_new", "pool_resize"], {"function": "pool_free", "argument": 1}, {"pool_new": 1, "pool_resize": 3}, {x["function"]: x for x in (give, move)}))
        for words in ("begins at a multiple of 8: assumed", "A block from pool_resize begins at a multiple of 16: assumed", "A block from pool_resize begins with the old bytes, as many as the old block has, but no more than were asked for, as far as they could be read at the call", "were given back or moved.", "assumed is that pool_new, pool_resize and pool_free belong together",
                      "by Example.gives_pool_new:", "by Example.moves_pool_resize: there is a call that meets all conditions, in which the function comes to a call of pool_resize with a block that is not NULL", "`both_moves` says that both answers are possible there", "at 1 of 3 places where pool_resize is called"):
            self.assertIn(words, said)
        # An allocator that may end the program never answers NULL; the function beside it does.
        both = "\n".join(joint.replies_lines(["pool_new", "pool_resize"], [], ["pool_new", "pool_resize"], ["pool_new"]))
        self.assertIn("0 is NULL, everything else the address of the new block", both)
        self.assertIn("an allocator may answer so at any time. Only pool_new never answers NULL: assumed.", both)
        self.assertNotIn("Only ", "\n".join(joint.replies_lines(["pool_new", "pool_resize"], [], ["pool_new", "pool_resize"], [])))
        self.assertNotIn("Only ", "\n".join(joint.replies_lines(["pool_new"], [], ["pool_new"], ["pool_new"])))
        ends = "\n".join(joint.fresh_lines(["pool_new", "pool_resize"], None, {}, {x["function"]: x for x in (give | {"may_end": True}, move)}))
        self.assertEqual((ends.count("the new block is a possible answer there"), ends.count("both answers are possible there: NULL, with the old block still there")), (1, 1))
        # Alone: it is the one that takes the caller's block, too, and nothing belongs together.
        said = "\n".join(joint.fresh_lines(["pool_resize"], {"function": "pool_resize", "argument": 1}, {"pool_resize": 1}, {"pool_resize": move}))
        self.assertNotIn("belong together", said)
        self.assertIn("at 1 of 1 place where", said)
        handed = [{"place": "x0", "size": ""}]
        said = "\n".join(joint.handed_lines(handed, {"function": "pool_resize", "argument": 1}, moves=True))
        # `Example.moves_...` shows such a call, so the line for a function at a fixed place would be false here.
        for moves, shown in ((True, 0), (False, 1)):
            self.assertEqual("\n".join(joint.handed_lines(handed, {"function": "pool_resize", "argument": 1}, named=True, moves=moves)).count("shows no call in which pool_resize really gets a block"), shown)
        self.assertIn("pool_resize gets such a block in its argument x1. What is assumed of it stands above.", said)
        self.assertNotIn("it takes back exactly the block", said)
        self.assertIn("it takes back exactly the block", "\n".join(joint.handed_lines(handed, {"function": "pool_free", "argument": 1})))

    def test_malloc_and_free_behind_variables(self):
        """json_string of jansson calls `do_malloc` and `do_free`, two variables of the program."""
        first, second = "the function whose address stands in the variable do_malloc", "the function whose address stands at byte 8 of the variable table"
        got = {"function": first, "contract": "malloc", "variable": "do_malloc", "theorem": "gives_at_0"}
        gone = {"function": second, "contract": "free", "variable": "table", "theorem": "gives_at_1"}
        said = "\n".join(joint.contract_lines([got, gone]))
        for words in ("The function whose address stands in the variable do_malloc IS TAKEN FOR malloc OF THE C LIBRARY: that is a premise of this result.", "at byte 8 of the variable table IS TAKEN FOR free OF THE C LIBRARY", "does what C says of malloc. It may also change memory of its own, but none that this statement describes",
                      "Meant is each time the address that stands there at the start of the call", "that do_malloc and table are unchanged at the end", "that one function must do what C says of malloc at the calls named for malloc, and what C says of free at those named for free. An ordinary malloc or free does not", "another function of which something is assumed here"):
            self.assertIn(words, said)
        alone = "\n".join(joint.contract_lines([got]))
        self.assertIn("that do_malloc is unchanged at the end. Assumed for this is that no assumed function changes it.", alone)
        self.assertIn("another function of which something is assumed here", alone)
        self.assertNotIn("same address", alone)
        # Two pointers in ONE variable, the usual struct of hooks: no sentence may speak of "the address that stands in table".
        both = "\n".join(joint.contract_lines([got | {"function": "the function whose address stands in the variable table", "variable": "table"}, gone]))
        self.assertIn("goes to it, and that table is unchanged at the end. Assumed for this is that no assumed function changes it.", both)
        self.assertNotIn("the address that stands in table", both)
        self.assertIn("same address", both)
        self.assertNotIn("same address", "\n".join(joint.contract_lines([got, got | {"function": "another"}])))       # Two that are both malloc: one function can be both.
        self.assertEqual(joint.contract_lines([]), [])
        behind = lambda who, **sites: {"function": who, "room": 4096, "library": True, "calls": [], "inner": [], "jumps": []} | sites
        contracts = {first: got, second: gone}
        said = "\n".join(joint.pointer_lines([behind(first, calls=[F]), behind(second, inner=[F + 4])], {"f": (F, (0xD63F0120, 0xD61F0200, RET))}, False, [first, second], contracts=contracts))
        for words in ("NOT PROVED: The function whose address stands in the variable do_malloc does what the claim says of `malloc`", "at least as many bytes as x0 says", "NOT PROVED: The function whose address stands at byte 8 of the variable table does what the claim says of `free`",
                      "at the start of the call the variable must hold the address of a function that does what C says of malloc", "does what C says of free", "The address must not lie in the compared code: neither in the function itself nor"):
            self.assertIn(words, said)
        for words in ("its description in the statement", "The author of the proof wrote this description", "whoever calls the function must put"):
            self.assertNotIn(words, said)
        said = "\n".join(joint.fresh_lines([first], {"function": second, "argument": 0}, {first: 1}, contracts=contracts))
        for words in ("What stands in a new block from malloc is unknown", "by Example.gives_at_0:", "belong together", "begins at a multiple of 16"):
            self.assertIn(words, said)
        self.assertNotIn("holds zeros", said)
        self.assertIn("A new block from calloc holds zeros", "\n".join(joint.fresh_lines([first], contracts={first: got | {"contract": "calloc"}})))

    def test_the_whole_answer_with_malloc_behind_a_variable(self):
        who, blr = "the function whose address stands in the variable count", 0xD63F0000 | 9 << 5
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}], "rooms": [], "system": [who], "gives": [who], "described": [], "structs": [], "unlisted": [who],
                 "contracts": [{"function": who, "contract": "malloc", "variable": "count", "theorem": "gives_at_0"}]}
        data = file((blr, bl(TEXT + 4, G), blr, RET))
        def ask(found, variables=(False,), *more):
            return self.asked("--joint", "--callee", "g", *(("--variable", "count") if variables else ()), *more, data=data, found={"errnoOf": []} | found, answer={"variables": [*variables]})[0]
        said = ask(found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        lines = said.splitlines()
        verdict = next(i for i, line in enumerate(lines) if line.startswith("CHECKED, CONDITIONAL on"))
        self.assertIn(f"{who}, NOT A PASS", lines[verdict])
        self.assertTrue(lines[verdict + 1].startswith("The function whose address stands in the variable count IS TAKEN FOR malloc OF THE C LIBRARY"), lines[verdict + 1])
        for line in ("shares a byte with ANY of that memory is not covered", "does what the claim says of `malloc`", "NEW MEMORY, from the function whose address stands in the variable count", "by Example.gives_at_0:", "SYSTEM CALLS. Say this in your answer"):
            self.assertIn(line, said)
        for line in ("OWN MEMORY", "written by the author of this proof", "ALLOCATOR OF THE PROGRAM'S OWN"):
            self.assertNotIn(line, said)
        # What the judge says must fit together: a variable that --variable has compared with the file, a contract that deals with blocks, system calls, a place behind a register, no description.
        one, = found["contracts"]
        for wrong in ({"contracts": [one | {"variable": "other"}]}, {"contracts": [one | {"contract": "strlen"}]}, {"contracts": [one | {"function": "another"}]}, {"system": []}, {"contracts": []}, {"described": [TOLD | {"function": who}]}):
            self.assertIn("did not answer for everything", ask(found | wrong), wrong)
        self.assertIn("did not answer for everything", ask(found, ()))
        self.assertIn("did not say for each function that hands out new blocks", ask(found | {"gives": []}))
        self.assertIn("did not say for each described function what it does to `errno`", ask(found | {"errnoOf": [[who, "any"]]}))

    def test_a_described_function_behind_a_variable(self):
        who, blr = "the function whose address stands in the variable count", 0xD63F0000 | 9 << 5
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}], "rooms": [], "described": [TOLD | {"function": who}], "structs": [], "unlisted": [who], "errnoOf": [[who, "any"]],
                 "holders": [{"function": who, "variable": "count"}]}
        data = file((blr, bl(TEXT + 4, G), blr, RET))
        def ask(found, variables=(False,)):
            return self.asked("--joint", "--callee", "g", *(("--variable", "count") if variables else ()), data=data, found=found, answer={"variables": [*variables]})[0]
        said = ask(found)
        self.assertEqual(self.code, check.CONDITIONAL, said)
        for line in ("at the start of the call the variable count must hold the address of a function that does what its description says. This check has not looked which function stands there.",
                     "Shown is that each of these calls goes to it, and that count is unchanged at the end. Assumed for this is that no assumed function changes it."):
            self.assertIn(line, said)
        for line in ("whoever calls the function must put", "OF THE C LIBRARY: that is a premise", "that one function must do both"):
            self.assertNotIn(line, said)
        for wrong in ({"holders": [{"function": who, "variable": "other"}]}, {"holders": [{"function": "another", "variable": "count"}]}):
            self.assertIn("did not answer for everything", ask(found | wrong), wrong)
        two = "\n".join(joint.pointer_lines([x | {"function": n} for n in (who, "the function whose address stands in x1") for x in found["pointers"]], {"f": (F, (blr, RET))}, False, holders={who: "count"}))
        self.assertEqual(two.count("that one function must do both"), 1)
        self.assertEqual(two.count("whoever calls the function must put"), 1)

    def test_an_allocator_as_the_only_assumed_function(self):
        """No contract of the library and no description stands beside it. What it keeps for itself must be said all the same."""
        who = "the function whose address stands at [x1]"
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}], "rooms": [], "system": [who], "gives": [who], "named": [], "structs": [], "unlisted": [who],
                 "allocators": [{"function": who, "theorem": "gives_at_0", "registers": [1], "bits": [64], "align": 1, "zeros": False, "may_end": False}]}
        blr = 0xD63F0000 | 9 << 5
        said, _ = self.asked("--joint", "--callee", "g", data=file((blr, bl(TEXT + 4, G), blr, RET)), found=found, answer={"variables": []})
        for line in (f"CHECKED, CONDITIONAL on {who}, NOT A PASS", f"OWN MEMORY of {who}: ", "nor with a block that is given out", "A call in which memory of an argument, a variable or the stack that the function uses shares a byte with ANY of that memory is not covered",
                     "The statement names no memory."):
            self.assertIn(line, said)

    def test_an_array_whose_length_the_caller_chooses(self):
        for use, right, wrong in (("read", "may be read. None of their bytes may lie in the stack that the function uses, nor in other memory that the statement names as changed.", "read and written"),
                                  ("update", "may be read and written. None of their bytes may lie in the stack that the function uses, nor in other memory that the statement names.", "names as changed")):
            line, = joint.untold_lines([[use, "elements of 4 bytes at x0"]])
            for part in ("LENGTH NOT IN THE HEADER: elements of 4 bytes at x0. The header doesn't say how long this array is.", "holds for every length n that `allowed` permits: look there", right):
                self.assertIn(part, line)
            self.assertNotIn(wrong, line)
            self.assertNotIn("of its own", line)
        self.assertEqual(joint.untold_lines([]), [])
        both = joint.untold_lines([["update", "elements of 4 bytes at x0"], ["read", "elements of 1 byte at x1"]])
        self.assertEqual(["Each of these arrays has a length of its own." in line for line in both], [True, True])

    def test_an_array_that_begins_at_a_pointer_plus_a_number(self):
        line, = joint.pointer_plus_number_lines([["elements of 1 byte, as many as the 4-byte number at x0 + 12", "[x0]", "the 4-byte number without a sign at x0 + 8, or 0 if x0 is NULL"]])
        for part in ("BEGINS AT A POINTER PLUS A NUMBER FROM MEMORY: elements of 1 byte", "The pointer is [x0]. The number is the 4-byte number without a sign at x0 + 8, or 0 if x0 is NULL", "it counts BYTES",
                     "NOT covered: a call in which pointer + number", "If the pointer is NULL (0), the call is covered at most if the array has no elements. Because of this array nothing is asked", "is more than 2^55", "Other memory that the statement names may lie there, and keeps its own conditions."):
            self.assertIn(part, line)
        self.assertEqual(joint.pointer_plus_number_lines([]), [])

    def test_a_function_is_assumed_or_compared_not_both(self):
        self.refused("g is given with --assumed and once more", "--joint", "--library", "strlen", "--callee", "g", "--assumed", "g", "--variable", "count")

    def test_the_whole_answer_with_an_allocator_behind_a_pointer(self):
        who = "the function whose address stands at [x1]"
        one = {"function": who, "theorem": "gives_at_1", "registers": [1], "bits": [64], "align": 1, "zeros": False, "may_end": False}
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [], "inner": [], "jumps": []}], "system": [who], "gives": [who], "allocators": [one], "named": ["16 bytes at x1"]}
        said, _ = self.asked(found=found)
        for line in ("The function whose address stands at [x1] HANDS OUT NEW MEMORY AS AN ALLOCATOR OF THE PROGRAM'S OWN: that is the author's word", f"What {who} does was written by the author of this proof, not taken from the library's reviewed list",
                     "IS AN ALLOCATOR OF THE PROGRAM'S OWN. The author of the proof says so", "\n     - 16 bytes at x1\n     - the variable count, 8 bytes\n", "Nothing is assumed about the alignment of the block", "by Example.gives_at_1:"):
            self.assertIn(line, said)
        self.assertIn("The list of calls names it, so `value` says", said)
        self.assertIn(f"OWN MEMORY of {who}: what this function keeps for itself counts like the C library's own memory. It may change, and nothing is said about its contents afterwards. "
                      "It must not share a byte with memory that the statement describes, nor with the stack, nor with a block that is given out.", said)
        self.assertIn("could say what the function passes there", self.asked(found=found | {"unlisted": [who]})[0])
        self.assertLess(said.index("HANDS OUT NEW MEMORY AS"), said.index("IS AN ALLOCATOR OF THE PROGRAM'S OWN. The author"))
        for wrong in (dict(gives=[]), dict(allocators=[]), dict(system=[]), dict(allocators=[one | {"function": "strlen"}]), dict(allocators=[one, one | {"function": "g"}])):
            said, _ = self.asked(found=found | wrong)
            self.assertIn("NOT CHECKED: ", said, wrong)

    def test_the_whole_answer_with_a_function_that_moves_a_block(self):
        who = "the function whose address stands at [x1]"
        one = {"function": who, "theorem": "moves_at_1", "registers": [2], "bits": [64], "align": 1, "zeros": False, "may_end": False, "moves": 1}
        found = {"pointers": [{"function": who, "room": 64, "library": True, "calls": [], "inner": [], "jumps": []}], "system": [who], "gives": [who], "allocators": [one], "named": ["16 bytes at x1"]}
        said, _ = self.asked(found=found)
        for line in ("The function whose address stands at [x1] MAKES BLOCKS LARGER OR SMALLER, for an allocator of the program's own: that is the author's word and a premise of this result.", "stands in the list of calls: read in `value` whether it is right",
                     f"What {who} does was written by the author of this proof, not taken from the library's reviewed list", "\n     - 16 bytes at x1\n     - the variable count, 8 bytes\n", "by Example.moves_at_1:", f"OWN MEMORY of {who}: "):
            self.assertIn(line, said)
        self.assertEqual(said.count(joint.STILL_USABLE), 1)
        self.assertNotIn("HANDS OUT NEW MEMORY AS", said)
        self.assertNotIn("ONE ALLOCATOR", said)
        self.assertLess(said.index("MAKES BLOCKS LARGER OR SMALLER"), said.index("MAKES A BLOCK LARGER OR SMALLER"))
        self.assertIn("is NOT SHOWN: the list of calls leaves this function out", self.asked(found=found | {"unlisted": [who]})[0])
        for wrong in (dict(gives=[]), dict(allocators=[]), dict(system=[]), dict(allocators=[one | {"moves": 2}]), dict(allocators=[one | {"function": "strlen"}]), dict(allocators=[one, one | {"function": "g"}])):
            said, _ = self.asked(found=found | wrong)
            self.assertIn("NOT CHECKED: ", said, wrong)

    def test_the_list_of_calls_with_new_blocks(self):
        said = "\n".join(joint.replies_lines(["malloc", "calloc"], ["strlen", "calloc"]))
        for line in ("THE LIST OF CALLS names malloc. ", "every call of the functions that `listed` names, in this order", "each with all 64 bits", "0 is NULL, everything else the address of the new block",
                     "The statement doesn't say why an answer was NULL", "stands in `value`: read it there", "What x1 holds after malloc, nobody promises"):
            self.assertIn(line, said)
        self.assertNotIn("calloc", said)
        # The function that takes back is in the list, too: it must be named, and `r.x0` is spoken of for malloc alone.
        said = "\n".join(joint.replies_lines(["malloc"], ["strlen"], ["strlen", "free", "malloc"]))
        for line in ("THE LIST OF CALLS names malloc and free. ", "those of malloc with all 64 bits", "`r.x0` of a call of malloc is its answer", "For free the list says, too, how often and when the function calls it"):
            self.assertIn(line, said)
        self.assertEqual(joint.replies_lines(["malloc"], ["strlen"], ["strlen", "malloc"]), joint.replies_lines(["malloc"], ["strlen"]))
        for gives, unlisted in ((["malloc"], ["malloc"]), ([], []), (None, ["strlen"])):
            self.assertEqual(joint.replies_lines(gives, unlisted), [])
        if "gives.listed" in joint.opened():
            self.assertLessEqual({"gives", "listed"}, joint.opened())

    def test_new_blocks_open_only_with_their_words(self):
        """Whoever opens malloc or calloc by name needs `.gives`, and that needs the words for functions with system calls."""
        for name in joint.BLOCKS:
            self.assertIn(name, joint.CONTRACTS)
        if "gives" in joint.opened():
            self.assertIn("assumed.system", joint.opened())

    def test_blocks_open_only_after_system_calls(self):
        """An allocator may ask Linux for memory. So whoever opens `handed` needs the words for functions with system calls first."""
        if "handed" in joint.opened():
            self.assertIn("assumed.system", joint.opened())

    def test_the_last_jump(self):
        bl = lambda at, to: 0x94000000 | (to - at) // 4 & (1 << 26) - 1
        b = lambda at, to: bl(at, to) & ~(1 << 31)
        BR, RET = 0xD61F0060, 0xD65F03C0
        def ways(first, second=(BR,)):
            codes = {"f": (0x1000, first), "g": (0x2000, second), "h": (0x3000, (BR,))}
            return joint.last_jumps(codes), {k: v for k, v in joint.registers(codes).items() if v}
        self.assertEqual(ways((b(0x1000, 0x2000),))[0]["g"], ["jumps"])                                # f ends with a jump to g, and g with br: V010
        self.assertEqual(ways((bl(0x1000, 0x2000), RET))[0]["g"], ["inner"])
        self.assertEqual(ways((bl(0x1000, 0x2000), b(0x1004, 0x2000)))[0]["g"], ["inner", "jumps"])
        self.assertEqual(ways((b(0x1000, 0x2000),), (b(0x2000, 0x3000),))[0]["h"], ["jumps"])          # By two jumps
        self.assertEqual(ways((bl(0x1000, 0x2000), RET), (b(0x2000, 0x3000),))[0]["h"], ["inner"])     # A call, then a jump
        self.assertEqual(ways((RET,))[0]["g"], ["inner", "jumps"])                                     # No way seen: nothing is left out
        self.assertEqual(ways((b(0x1000, 0x2000),), (b(0x2000, 0x3000),))[1], {"jumps": [0x3000]})
        self.assertEqual(ways((bl(0x1000, 0x2000), BR))[1], {"inner": [0x2000, 0x3000], "jumps": [0x1004, 0x3000]})

    def test_the_last_jump_behind_a_pointer(self):
        """f reaches g only through a register, and g ends with a jump into strlen, or into a function that does."""
        jump = lambda at, to: 0x14000000 | (to - at) // 4 & (1 << 26) - 1
        BLR, BR = 0xD63F0020, 0xD61F0020
        stub = mock.Mock(at=0x5000); stub.name = "strlen"
        def ways(first, second=(jump(0x2000, 0x5000),), third=(RET,), loose=("g",)):
            codes = {"f": (0x1000, first), "g": (0x2000, second), "h": (0x3000, third)}
            one, = joint.far(codes, {("g", 0): stub}, (), loose)
            return {k: one[k] for k in ("calls", "inner", "jumps") if one[k]}
        self.assertEqual(ways((BLR, RET)), {"inner": [0x2000]})
        self.assertEqual(ways((BR,)), {"jumps": [0x2000]})
        self.assertEqual(ways((BLR, RET), (jump(0x2000, 0x3000),), (jump(0x3000, 0x5000),)), {"inner": [0x3000]})        # By a second jump
        self.assertEqual(ways((BLR, RET), (BR,), (jump(0x3000, 0x5000),), ("g", "h")), {"inner": [0x3000]})             # g leads to h by a register, too
        with self.assertRaisesRegex(SystemExit, "g, instruction 0: g ends with a jump into strlen, and g can be reached in two ways: by a call, and by jumps alone"):
            ways((BLR, BR))
        codes = {"f": (0x1000, (BLR, RET)), "g": (0x2000, (BR,))}
        self.assertEqual(joint.registers(codes, ("g",)), {"calls": [0x1000], "inner": [0x2000], "jumps": []})

    def test_words_for_a_list(self):
        one = {"nodes": [{"size": 24, "align": 8, "fields": [[0, [8, [1, []]]], [8, [8, [1, []]]], [16, [8, [1, [[1, 1], [5, 9]]]]]], "written": True}], "links": [{"source": 0, "offset": 8, "target": 0, "into": 0}],
               "first": [[["x0", 0], 0]], "orders": [[0, ["x0", 8]]], "ends": True}
        said = "\n".join(joint.list_lines([one], True, True))
        for words in ("A LIST LINKED BY POINTERS. The first pointer is the 8 bytes at offset 0 behind x0. From each node the next one is found by its 8 bytes at offset 8, up to a 0 pointer.", "24 bytes; the function reads and changes them.",
                      "offset 16: 8 bytes, covered only with the values 1 or 5 to 9, in EVERY node", "A list that runs in a circle is NOT covered.", "every node begins at a multiple of 8, and all its 24 bytes are readable AND WRITABLE, also in nodes that this call only reads", "no node shares a byte with another node",
                      "An empty list (first pointer 0) IS covered unless `allowed` says otherwise.", "Every length is covered, unless `allowed` says otherwise. The result gives no bound on the number of steps.", "CONDITION: each node points back to the one before it (offset 0; the first one holds 0), and the pointer to the last node (the 8 bytes at offset 8 behind x0) is right",
                      "A list in which one of these pointers is wrong is NOT covered", "READ IT: which node is gone, which is the first"):
            self.assertIn(words, said)
        self.assertNotIn("found no condition", said)
        # With `steps` in the statement there is a bound, and nobody says that there is none.
        said = "\n".join(joint.list_lines([one], True, True, True))
        self.assertIn("Every length is covered, unless `allowed` says otherwise.", said)
        self.assertNotIn("number of steps", said)
        # Only read, no order, nothing in `allowed`, first pointer in a register.
        reads = one | {"nodes": [one["nodes"][0] | {"written": False}], "first": [[["x3", None], 0]], "orders": []}
        said = "\n".join(joint.list_lines([reads]))
        for words in ("The first pointer is x3.", "the function only reads them", "ASSUMED: every node begins at a multiple of 8, and all its 24 bytes are readable.", "no node shares a byte with memory named here that is written, or with the lent stack", "(first pointer 0) IS covered.", "Every length is covered. The result gives no bound on the number of steps.",
                      "`check` found no condition on pointers BACK: that each node points back to the one before it, and that a pointer to the last node is right.", "If it says nothing, the result covers lists in which they are wrong, too."):
            self.assertIn(words, said)
        self.assertNotRegex(said, "WRITABLE|CONDITION:|AFTERWARDS|another node")
        self.assertIn("behind the pointer at [x0 + 8]", "\n".join(joint.list_lines([one | {"first": [[["[x0 + 8]", 16], 0]]}])))
        self.assertEqual(joint.list_lines([]), [])
        # A form for which there are no words is never told as if it were this one.
        for more in ({"nodes": one["nodes"] * 2}, {"links": one["links"] * 2}, {"first": one["first"] * 2}, {"links": [one["links"][0] | {"into": 8}]}, {"ends": False}):
            with self.assertRaisesRegex(SystemExit, "NOT CHECKED: joint.py has words only for one list"):
                joint.list_lines([one | more])
        # The node that is handed over.
        node = {"kind": "node", "list": 0, "field": 16, "equals": ["x1", None]}
        said = "\n".join(joint.handed_lines([node], {"function": "free", "argument": 0}, True, True, (), [one]))
        for words in ("MAY BE GIVEN BACK to `free`, by this rule at most one block: the FIRST node of the list whose 8 bytes at offset 16 at the call equal x1, with all its 24 bytes. If no node fits, this rule names no block. If several fit, only the first. If x1 is 0, this rule names no block",
                      "a block of its own from this library's `malloc`, `calloc`, `realloc` or `reallocarray`, not yet given back", "If it is given back, what the statement names as its contents afterwards means NOTHING", "or it lies wholly inside the bytes named above", "THE HEAP IS IN ORDER"):
            self.assertIn(words, said)
        self.assertNotIn("named below", said)
        # Beside it blocks that are named by one pointer each, and a function of the caller that takes them back.
        by_field, plain = node | {"equals": ["x0", 88]}, lambda place, size: {"kind": "at", "place": place, "size": size}
        said = "\n".join(joint.handed_lines([by_field, plain("x0", 96), plain("[x0 + 88]", 40)], {"function": "the function behind x1", "argument": 0}, False, False, (), [one]))
        for words in ("at the call equal the 8 bytes at offset 88 behind x0 (the pointer at [x0 + 88], named below), with all its 24 bytes. If no node fits, this rule names no block.", "a block of its own that came from the allocator to which the function behind x1 belongs, not yet given back",
                      "The block has at least 96 bytes.", "The block has at least 40 bytes.", "No two of ALL these blocks begin at the same address"):
            self.assertIn(words, said)
        self.assertNotIn("this library's", said)
        said = "\n".join(joint.handed_lines([plain("[x0 + 88]", 40), by_field], {"function": "free", "argument": 0}, False, True, (), [one]))
        self.assertIn("(the pointer at [x0 + 88], named above)", said)
        self.assertIn("equal x1 (the pointer x1, named below)", "\n".join(joint.handed_lines([node, plain("x1", 40)], {"function": "free", "argument": 0}, False, True, (), [one])))
        self.assertIn("equal the 8 bytes at offset 8 behind x1, with", "\n".join(joint.handed_lines([node | {"equals": ["x1", 8]}], {"function": "free", "argument": 0}, True, True, (), [one])))

    def test_what_is_open(self):
        real, names = READ_OPENED(), ALL
        self.assertLessEqual({"code", "assumed", "arrays", "known.strlen", "fixed"}, real)
        self.assertLessEqual(real, ALL)
        self.assertFalse(real & {"assumed.outside", "assumed.keeps", "lists.more", "nodes", "described.fpcr", "use.scratch", "changed.upTo", "changed.endAt", "changed.anywhere", "changed.given", "changed.stored", "counted.stored"})
        strlen = [dict(name="strlen", contract="strlen", jumps=[8], inner=[8])]
        everything = dict(moved=True, variables=["count"], constants=["tab"], callees=["g"], signs=True, slot=8, functions=strlen)
        nothing = dict(moved=False, variables=[], constants=[], callees=[], signs=False, slot=None, functions=[])
        joint.refuse_closed(**everything)
        for name, how in (("outer", {"foreign": [(48, "stderr")]}), ("anywhere", {"moved": True}), ("fixed", {}), ("vars", {"variables": ["count"]}), ("data", {"constants": ["tab"]}), ("reaches", {"callees": ["g"]}), ("signs", {"signs": True}), ("guard", {"slot": 0}),
                          ("assumed.jumps", {"functions": [strlen[0] | {"inner": []}]}), ("assumed.inner", {"functions": [strlen[0] | {"jumps": []}]}), ("known.strlen", {"functions": [strlen[0] | {"jumps": [], "inner": []}]}), ("exits", {"exits": [dict(name="abort", start=8)]})):
            with mock.patch.object(joint, "opened", return_value=names - {name}), self.assertRaisesRegex(SystemExit, rf"not opened yet for .*\({name}\)"):
                joint.refuse_closed(**nothing | how)

    def test_vector_registers(self):
        self.assertEqual(joint.vector_lines("kept", []), [])
        self.assertIn("strlen may change them", "\n".join(joint.vector_lines("kept", ["strlen"])))
        self.assertIn("The theorem does not say what v0 holds", "\n".join(joint.vector_lines("used", [])))
        float_ = "\n".join(joint.vector_lines("float", []))
        self.assertNotIn("The theorem does not say what v0 holds", float_)
        self.assertIn("If the statement names no result in v0 (`.float ... none`), it does not say what v0 holds.", float_)
        self.assertNotIn(".float ... none", "\n".join(joint.vector_lines("used", [])))


class FormOnly(unittest.TestCase):
    def said(self, **left):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            code = joint.form_only({"statement": "S", "definitions": [], "meanings": [], "may_leave_out": left}, "f", [], {"never": False, "errno": False, "pointers": [], "described": [], "allocators": [], "exits": []})
        self.assertEqual(code, 5)
        return out.getvalue()

    def test_what_is_left_out_stands_in_whole_lines(self):
        """It was printed with one letter on each line."""
        text = self.said(allowed="x.x 0 \u2260 0")
        self.assertIn("\n\nMAY LEAVE OUT INPUTS: the statement says nothing about a call that does not meet this condition", text)
        self.assertIn("x.x 0 \u2260 0\n", text)
        self.assertNotIn("\nM\n", text)
        self.assertNotIn("LEAVE OUT", self.said())


class FixedAddresses(unittest.TestCase):
    """A program with fixed addresses: what a call of a library's function reaches there."""
    CALL = bl(TEXT, STUB), RET

    def inside(self, library, address=STUB, **how):
        return stubs.inside(test_shared_libraries.program(**{"words": self.CALL, **how}), address, library)

    def test_a_stub_for_the_loader(self):
        with self.assertRaisesRegex(ValueError, "only when it is called for the first time.*Link the program with -z now"):
            self.inside(["puts"])
        self.assertIsNone(self.inside(["strlen"]))
        # The table of symbols says strlen, the entry for the loader says puts. The loader counts.
        self.assertIsNone(self.inside(["strlen"], more=[("strlen", STUB, STUB_WORDS)]))

    def test_a_first_call(self):
        """Linked without -z now: only the joint claim lets the call through, and only if the slot leads to the head of the linker's table."""
        T, head = test_shared_libraries, TEXT + 0x300
        data, room = bytearray(T.program(words=self.CALL)), T.GOT + 16
        with self.assertRaisesRegex(ValueError, "the loader fills the slot .* of puts at the first call, and it doesn't lead to the linker's table before that"):
            stubs.inside(bytes(data), STUB, ["puts"], True)
        pages = (room >> 12) - (head + 4 >> 12)
        struct.pack_into("<5I", data, head, 0xA9BF7BF0, 0x90000010 | (pages & 3) << 29 | (pages >> 2 & (1 << 19) - 1) << 5, 0xF9400211 | (room & 0xfff) >> 3 << 10, 0x91000210 | (room & 0xfff) << 10, 0xD61F0220)
        struct.pack_into("<Q", data, T.SLOT - T.DATA + T.ALIGN, head)
        found = stubs.inside(bytes(data), STUB, ["puts"], True)
        self.assertEqual((found.name, found.at, found.slot, found.late), ("puts", STUB, T.SLOT, True))
        with tempfile.TemporaryDirectory() as folder:
            elf, outside = Path(folder) / "p", {}
            elf.write_bytes(data)
            paths.reached(elf, "f", (), (), (), library=["puts"], outside=outside)
            self.assertEqual([(at, stub.name, stub.late) for at, stub in outside.items()], [(("f", 0), "puts", True)])
            with self.assertRaisesRegex(SystemExit, "only when it is called for the first time"):
                paths.reached(elf, "f", (), (), (), library=["puts"])

    def test_a_stub_of_an_ifunc(self):
        for more in ((), (("memcmp", STUB, STUB_WORDS),)):
            found = self.inside(["memcpy", "memcmp"], ifunc="memcpy", more=more)
            self.assertEqual((found.name, found.at, found.chosen), ("memcpy", STUB, True))
            self.assertIsNone(self.inside(["memcmp"], ifunc="memcpy", more=more))

    def test_no_program_variable_with_shared_libraries(self):
        # tricks_joint has no trial for such a file: `check` stops before it looks at the statement.
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p"
            elf.write_bytes(test_shared_libraries.program())
            with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", folder, "--joint", "--variable", "count"]), \
                    self.assertRaisesRegex(SystemExit, r"--variable: the file (names a dynamic loader|has a dynamic section)"):
                check.main()

    def test_a_function_of_the_file(self):
        found = self.inside(["g"], TEXT + 0x200)
        self.assertEqual((found.name, found.at, found.chosen, found.slot), ("g", TEXT + 0x200, False, None))
        self.assertIsNone(self.inside(["strlen"], TEXT + 0x200))
        with self.assertRaisesRegex(ValueError, "g and strlen are names of one address"):
            self.inside(["g", "strlen"], TEXT + 0x200, more=[("strlen", TEXT + 0x200, (ADD, RET))])

    def test_a_last_jump_leaves_x30_open(self):
        far = lambda **more: dict(name="strlen", contract="strlen", start=G, calls=[], inner=[], jumps=[]) | more
        self.assertEqual(joint.last_jump_lines([far(calls=[F])], []), [])
        self.assertEqual(joint.last_jump_lines([far(inner=[F])], []), [])                        # A called function ends so: x30 is its own return address, which our function no longer needs.
        line, = joint.last_jump_lines([far(calls=[F], jumps=[F + 4])], [{"function": "the function at [x0]", "jumps": [F + 8]}])
        self.assertIn("a jump into strlen and the function at [x0]", line)
        self.assertIn(". What it jumps to returns straight to the caller. ", line)
        self.assertEqual(joint.last_jump_lines([far(jumps=[F + 4])], [], ["fail"]), joint.last_jump_lines([far(jumps=[F + 4])], []))          # The one that may end the program is only called.
        self.assertEqual(joint.last_jump_lines([far(calls=[F], jumps=[F + 4])], [{"function": "the function at [x0]", "jumps": [F + 8]}], ["strlen"]),
                         [line.replace("What it jumps to returns straight", "If what it jumps to comes back, it returns straight")])
        self.assertIn("DOES NOT SAY WHAT x30 HOLDS", line)
        self.assertIn("WHEN THE FUNCTION RETURNS, x19 to x29 are as before.", line)                      # At an exit the claim tells no kept register.

    def test_what_the_answer_says_about_it(self):
        for chosen, words in ((False, "has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code."), (True, "stub of an IFUNC with this name: the program picks the code when it starts")):
            text = "\n".join(joint.far_lines([dict(name="strlen", contract="strlen", start=G, calls=[F], inner=[], jumps=[])], [{"function": "strlen", "room": 512}],
                                             {("f", 0): stubs.Inside("strlen", G, chosen)}, {"f": (F, [0, RET])}))
            self.assertIn(words, text)
            self.assertNotIn("LD_PRELOAD", text)
            self.assertNotIn("the slot", text)
            self.assertIn("neither in the function nor in strlen:", text)
        # A function that the author described is named there, too: it need not be one of a library.
        two = [dict(name=n, contract=c, start=G + at, calls=[F], inner=[], jumps=[]) for n, c, at in (("strlen", "strlen", 0), ("adjust", "", 64))]
        # The jump could not be compared with the unwind table. A call of the same function doesn't take that sentence away.
        one, calls = dict(name="adjust", contract="", start=G, calls=[F], inner=[], jumps=[F + 4]), {("f", 1): stubs.Inside("adjust", G, False, "rule 0x13"), ("f", 0): stubs.Inside("adjust", G, False)}
        self.assertIn(f"  The file's unwind table can't be read (rule 0x13), so nothing shows whether a function begins at {G:#x}, to which the code jumps. At this address the program file has",
                      "\n".join(joint.far_lines([one], [{"function": "adjust", "room": 0}], calls, {"f": (F, [0, 0, RET])})))
        text = "\n".join(joint.far_lines(two, [{"function": n, "room": 0} for n in ("strlen", "adjust")], {("f", i): stubs.Inside(x["name"], x["start"], False) for i, x in enumerate(two)}, {"f": (F, [0, RET])}))
        self.assertIn("neither in the function nor in strlen or adjust: no interrupt", text)

    def test_new_memory_beside_a_slot(self):
        """The judge names every function that hands out blocks, also one behind a variable. It has no stub, so its name can't come from there."""
        def said(gives, late=True):
            return "\n".join(joint.far_lines([dict(name="strlen", contract="strlen", start=G, calls=[F], inner=[], jumps=[])], [{"function": "strlen", "room": 976}],
                                             {("f", 0): stubs.Stub("strlen", G, 0x5010, "GLIBC_2.17", "libc.so.6", late)}, {"f": (F, [0, RET])}, gives=gives))
        behind = "the function in allocate"
        self.assertIn(f"ASSUMED: {behind} never hands out memory that holds a byte of the slot. Nobody has checked that.", said([behind]))
        self.assertIn(f"ASSUMED: malloc and {behind} never hand out memory that holds a byte of the slot. Nobody has checked that.", said(["malloc", behind]))
        self.assertNotIn("hand out memory", said([]).replace("hands out", "hand out"))
        self.assertNotIn("holds a byte of the slot", said([behind], late=False))

    def test_the_theorem_on_new_memory_beside_a_slot(self):
        """`own_gives` says nothing of the places that the loader fills."""
        for late, theorem in ((False, "own_gives"), (True, "own_gives_kept")):
            self.assertIn(f"The library's theorem `{theorem}` says that both answers are possible there, NULL and the new block.", "\n".join(joint.fresh_lines(["malloc"], None, {"malloc": 1}, late=late)))

    def test_the_whole_command(self):
        with tempfile.TemporaryDirectory() as folder:
            case, elf = Path(folder).resolve(), Path(folder).resolve() / "p.elf"
            elf.write_bytes(test_shared_libraries.program((bl(TEXT, TEXT + 0x200), RET)))
            (case / "OpenDoor/f").mkdir(parents=True)
            for part in check.PARTS:
                (case / f"OpenDoor/f/{part}.lean").write_text("-- nothing\n")
            (case / "OpenDoor/f.lean").write_text(listing.describe(elf, "f")[1])
            answer = ANSWER | {"variables": [], "joint": FOUND}

            def asked(*options):
                out = io.StringIO()
                argv = ["check", "--elf", str(elf), "--function", "f", "--dir", str(case), "--lean", "lean", *options]
                with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
                    try:
                        return check.main(), out.getvalue(), [c.args for c in run.call_args_list if judges(c.args[0])]
                    except SystemExit as stop:
                        return None, str(stop), []

            _, said, _ = asked("--joint", "--library", "g")
            self.assertIn("--library g: the library has contracts for strlen, ", said)
            _, said, _ = asked("--joint")
            self.assertIn("a call of g. The joint claim speaks of every function that is reached", said)
            _, said, _ = asked("--joint", "--never", "__stack_chk_fail")
            self.assertIn("a function with a stack guard in a program with fixed addresses that uses shared libraries is not supported yet", said)
            with mock.patch.dict(joint.CONTRACTS, g="strlen"):
                answer["joint"] = FOUND | {"rooms": [{"function": "g", "room": 512}]}
                code, said, judge = asked("--joint", "--library", "g")
            self.assertEqual(code, check.CONDITIONAL, said)
            self.assertNotIn("anywhere", judge[-1])
            facts = json.loads(next(x for x in judge[-1] if str(x).startswith("joint:"))[6:])
            self.assertEqual((facts["moved"], facts["far"]), (False, [{"name": "g", "contract": "strlen", "start": TEXT + 0x200, "calls": [TEXT], "inner": [], "jumps": []}]))
            for line in ("SHARED LIBRARIES. This program has fixed addresses", "A PLAIN LOOK at the code of g, which proves nothing", f"  f at {TEXT:#x}, 2 instructions"):
                self.assertIn(line, said)
            for line in ("base +", "FOR EVERY LOAD ADDRESS"):
                self.assertNotIn(line, said)


class Exits(unittest.TestCase):
    """A function that jumps to another one and never comes back, in a program with fixed addresses: `cbz x0, 2; ret; b g`."""
    G = TEXT + 0x200
    CODE = (0xB4000040, RET, 0x14000000 | (0x200 - 8) // 4)

    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()

    def asked(self, *options, words=CODE, told=(("g", [[0, 64], [1, 32]]),), joint_=("--joint",), found={}, **answer):
        """(exit code, what check prints or why it stops, the facts for the judge). Lean is played."""
        elf = self.dir / "p.elf"
        elf.write_bytes(test_shared_libraries.program(words))
        (self.dir / "OpenDoor/f").mkdir(parents=True, exist_ok=True)
        for part in check.PARTS:
            (self.dir / f"OpenDoor/f/{part}.lean").write_text("-- nothing\n")
        (self.dir / "OpenDoor/f.lean").write_text(listing.describe(elf, "f")[1])
        exits = [{"function": n, "registers": rs} for n, rs in told]
        answer = ANSWER | {"variables": [], "joint": FOUND | {"rooms": [], "counted": False, "exits": exits} | found} | answer
        argv, out = ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean", *joint_, *options], io.StringIO()
        with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                code, said = check.main(), out.getvalue()
            except SystemExit as stop:
                return None, str(stop), None
        judge = [c.args for c in run.call_args_list if judges(c.args[0])]
        return code, said, json.loads(next(x for x in judge[-1] if str(x).startswith("joint:"))[6:])

    def test_the_answer(self):
        code, said, facts = self.asked("--exit", "g")
        self.assertEqual(code, 0, said)
        self.assertEqual(facts["exits"], [{"name": "g", "start": self.G, "trap": False}])
        lines = said.splitlines()
        verdict = next(i for i, line in enumerate(lines) if line.startswith("CHECKED, NOT A PASS"))
        self.assertTrue(lines[verdict + 1].startswith("THIS FUNCTION DOES NOT ALWAYS COME BACK, by this statement: for some calls the statement ends where the function goes to g."), lines[verdict + 1])
        for line in ("THIS STATEMENT HAS TWO KINDS OF END", "Which calls these are, `value` above says", f"EXIT 0: g at {self.G:#x}. The kernel has compared this address", "instruction 2 of f jumps there (B).", "not a result for the caller", "comes back to the caller of the function that jumped",
                     "Nobody has compared the name with the code.", "There x0 (all 64 bits), the lower 32 bits of x1 (nothing about the bits above), the described memory",
                     "NOT SAID: what any other register holds, also x19 to x30 (after a BL, not even that x30 is the address behind it), the vector registers, the flags, FPCR and FPSR.", "NOT PROVED: that g does not come back.", "BEHIND AN EXIT NOTHING IS CLAIMED",
                     "The stack pointer is where it was at the call, or lower", "to the return, with this result, or to g, with what the statement says there.", "code stands at the address of each exit in memory"):
            self.assertIn(line, said)
        self.assertNotIn("LEFT OUT:", said)
        self.assertNotIn("ASSUMED, NOT PROVED", said)

    def test_a_function_that_never_comes_back(self):
        """Nothing in the answer may speak of a return, a result or kept registers of such a function."""
        code, said, _ = self.asked("--exit", "g", found={"never": True, "void": True, "vectors": "used"})
        self.assertEqual(code, 0, said)
        lines = said.splitlines()
        verdict = next(i for i, line in enumerate(lines) if line.startswith("CHECKED, NOT A PASS"))
        self.assertEqual(lines[verdict + 1], "THIS FUNCTION NEVER COMES BACK TO ITS CALLER, by this statement: for every call that it covers there is a run without interruption from the first instruction to g. In that run the function doesn't go on for ever before it gets there. "
                         "ASSUMED, not shown: that g does not come back. If one did, the statement would say nothing about what follows. There is no result for the caller. Say this in your answer, in plain words.".replace("If one did", "If it did"))
        for line in ("THIS STATEMENT HAS ONE KIND OF END: the function goes to this exit, and the statement ends there. ", "there is a run without interruption from the first instruction to g, with what the statement says there.",
                     "What they hold at an exit, the statement does not say.", "NOT PROVED: that g does not come back."):
            self.assertIn(line, said)
        for line in ("TWO KINDS OF END", "to the return, with this result", "After the call only the lower halves", "after the return", "x0 (`answer` in the header is `.void`", "names no result in v0", "what v0 holds", "are as before"):
            self.assertNotIn(line, said)
        two = [{"function": "g"}, {"function": "h"}]
        self.assertIn("a run without interruption from the first instruction to g or h. ", joint.exit_verdict(two, True, True))
        self.assertIn("Which of them comes for which call, `value` says. ASSUMED, not shown: that g and h do not come back.", joint.exit_verdict(two, True, True))
        self.assertIn("Which of them comes for which call, `value` says, or leaves open: look there.", joint.exit_verdict(two, False, True))
        told = joint.exit_verdict(two[:1], False, True, ["w"])
        self.assertIn("to g, or to a call of w that does not come back. ASSUMED", told)
        self.assertNotIn("go on for ever", told)          # `w` may do that.
        self.assertIn("The caller doesn't get them, for the function never comes back.", "\n".join(joint.fresh_lines(["malloc"], leaves=True, never=True)))
        self.assertIn("it is compared only when the checked function goes to an exit.", "\n".join(joint.end_lines([{"function": "w", "may_end": True}], {}, [], True, True)))
        self.assertIn("not even that the function gets to one of its exits:", check.leave_out_lines({"allowed": "x"}, joint=True, never=True))

    def test_when_an_end_is_sure(self):
        found = dict(one_answer=True, any_choice=False, unlisted=["read"], rooms=[{"function": "read"}], pointers=[], described=[{"may_end": False}], allocators=[])
        self.assertTrue(joint.sure_ends(found))
        self.assertTrue(joint.sure_ends(found | dict(rooms=[], unlisted=[], described=[])))
        for other in (dict(one_answer=False), dict(any_choice=True), dict(unlisted=[]), dict(pointers=[{"function": "p"}]), dict(described=[{"may_end": True}]), dict(allocators=[{"may_end": True}])):
            self.assertFalse(joint.sure_ends(found | other), other)
        g = [{"function": "g"}]
        self.assertTrue(joint.exit_verdict(g).startswith("\nTHIS FUNCTION DOES NOT ALWAYS COME BACK, by this statement: for some calls the statement ends where the function goes to g. It gives"))
        self.assertEqual(joint.exit_verdict(g, False), "\nTHIS FUNCTION MAY NOT ALWAYS COME BACK, by this statement: `value` allows that a call ends where the function goes to g. This check doesn't show that a call really ends there, nor that one really comes back. "
                         "The statement gives no result for a call that ends there and says nothing about what runs after that. Say in your answer, in plain words, for which calls that may happen.")
        self.assertEqual(joint.exit_verdict([], False), "")

    def test_what_is_left_and_gone_with_several_answers(self):
        left = lambda **more: next(x for x in joint.fresh_lines(["malloc"], **more) if x.startswith("WHAT IS LEFT"))
        self.assertTrue(left().startswith("WHAT IS LEFT: `fresh` in the statement (in `value`) names exactly the new blocks that are still given out at the end, each with its size and contents."))
        self.assertTrue(left(one_answer=False).startswith("WHAT IS LEFT: in each answer that `value` allows, `fresh` names exactly the new blocks that are still given out at the end, each with its size and contents."))
        self.assertIn("WHAT IS LEFT: in each answer", "\n".join(joint.dealing_lines([{"function": "a", "deals": {"takes": [], "align": 8}}], "f", one_answer=False)))
        gone = lambda **more: next(x for x in joint.handed_lines([{"place": "x0", "kind": "at", "size": 16, "but": [], "equals": None}], {"function": "free", "argument": 0}, **more) if x.startswith("WHAT IS GONE"))
        self.assertTrue(gone().startswith("WHAT IS GONE: at the end exactly the blocks are gone that `gone` in the statement names (in `value`). Every other"))
        self.assertTrue(gone(one_answer=False).startswith("WHAT IS GONE: in each answer that `value` allows, at the end exactly the blocks are gone that `gone` names there. Every other"))

    def test_a_function_of_another_file_called_through_the_table(self):
        """For it a description may not say that the library's memory stays, as behind a stub. The judge names it by its place, not by its name."""
        reached = [{"function": "the one at 48", "name": "note", "table": True}, {"function": "the one at 56", "name": "mine", "table": True}, {"function": "the one in a struct", "name": "parent_class", "table": False}]
        table = {0x1048: joint.outer.Number("note"), 0x1056: joint.outer.Number("mine", here=True), 0x1064: "parent_class"}
        self.assertEqual(joint.of_other_files(reached, table), {"the one at 48"})
        self.assertEqual(joint.of_other_files(reached, {}), {"the one at 48", "the one at 56"})

    def test_a_function_that_begins_beside_a_multiple_of_8(self):
        """Places in the loader's table are counted from the first instruction, so the header says how far it is from a multiple of 8. check compares that with the file."""
        line = lambda what, **how: joint.shape_lines([], [], [], [], [], [[what, 4, 8]], False, False, **how)
        said = "NEVER ALIGNED, as the header says (`shifts`): the address of the first instruction is 4 more than a multiple of 8. "
        self.assertEqual(line(joint.FIRST), [said + "That is so wherever Linux loads this file, because it places files at multiples of 4,096."])
        self.assertEqual(line(joint.FIRST, moved=False), [said + "That is so in every call, because this program always lies at the same address."])
        self.assertEqual(line("x1"), ["NEVER ALIGNED, as the header says (`shifts`): x1 is 4 more than a multiple of 8. A call in which it is not is not covered."])
        self.assertIn(f'return "{joint.FIRST}"', (Path(joint.__file__).parent / "judge.lean").read_text(encoding="utf-8"))
        fault = lambda more, n, start=0x494, moved=True: joint.shift_fault([["x1", 1, 8], [joint.FIRST, more, n]], "open_it", start, moved)
        for right in ((4, 8), (4, 16), (0x494, 4096)):
            self.assertEqual(fault(*right), "")
        self.assertEqual(fault(2, 8), "`shifts` in the statement says that the address of the first instruction is 2 more than a multiple of 8. In the program file open_it begins at 0x494, which is 4 more than a multiple of 8. Write `(.file, 4, 8)`.")
        self.assertIn("is 12 more than a multiple of 16. In the program file open_it begins at 0x494, which is 4 more", fault(12, 16))
        self.assertTrue(fault(4, 8, 0x490).endswith("which is a multiple of 8."))
        self.assertEqual(fault(1172, 8192), "`shifts` in the statement counts from a multiple of 8192. This file can be loaded at any multiple of 4,096, so nobody knows that number. Use a multiple of at most 4,096.")
        self.assertEqual((fault(1172, 8192, moved=False), joint.shift_fault([["x1", 1, 8]], "open_it", 0x490, True)), ("", ""))

    def test_a_long_name_stands_once(self):
        """The place of a function that is found from this file on stands in the first line about it. With two such functions the first paragraph names them in one sentence only."""
        one, two = "the function that the loader has entered for note", "the function at byte 16 of the struct behind parent_class"
        x = {"room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}
        said = "\n".join(joint.pointer_lines([x | {"function": one}, x | {"function": two}], {"f": (F, (0xD63F0000, RET))}, False, reached={one: True, two: False},
                                             standing={one: "its address stands 48 bytes after the first instruction", two: "its address stands there"}))
        for words in (f"ASSUMED, NOT PROVED: {one} (its address stands 48 bytes after the first instruction) does what", f"ASSUMED, NOT PROVED: {two} (its address stands there) does what"):
            self.assertEqual(said.count(words), 1)
        self.assertEqual(said.count("its address stands"), 2)
        self.assertEqual(joint.with_place("The function at x0 HANDS OUT", "the function at x0", "there"), "The function at x0 (there) HANDS OUT")
        self.assertEqual(joint.with_place("something else", "the function at x0", "there"), "something else")
        end, they = ". If one of these assumptions is false, this result says NOTHING.", ". What they do was written by the author of this proof, not taken from the library's reviewed list"
        own = [{"function": name, "position": i} for i, name in enumerate((one, two, "g"))]
        self.assertEqual(joint.first_words([one, two], own[:2], [one, two]), they + ". Nobody has proved the assumptions about them" + end)
        self.assertEqual(joint.first_words([one, two, "g"], own[:2] + [own[2] | {"reviewed": True}], [one, two]), joint.by_author(own[:2]) + ". Nobody has proved the assumptions about them" + end)
        self.assertEqual(joint.first_words([two], own[1:2], [two]), ". What it does was written by the author of this proof, not taken from the library's reviewed list. Nobody has proved the assumption about it. If that assumption is false, this result says NOTHING.")
        self.assertEqual(joint.first_words(["g"], own[2:], []), joint.by_author(own[2:]) + check.nobody_proved(["g"]))
        self.assertEqual(joint.first_words([one, "g"], [own[0], own[2]], [one]), joint.by_author([own[0], own[2]]) + check.nobody_proved([one, "g"]))

    def test_who_puts_the_address_there(self):
        """Not the caller, if it is found from this file on."""
        who = "the function that the loader has entered for note"
        x = {"function": who, "room": 64, "library": True, "calls": [F], "inner": [], "jumps": []}
        said = lambda **how: "\n".join(joint.pointer_lines([x], {"f": (F, (0xD63F0000, RET))}, False, **how))
        self.assertIn("This is a CONDITION ON THE CALLER: whoever calls the function must put the address of such a function there.", said())
        for table in (True, False):
            text = said(reached={who: table})
            self.assertNotIn("CONDITION ON THE CALLER", text)
            self.assertIn("This is a CONDITION: at the start of the call the address of a function that does what its description says must stand there. " + ("The loader writes it. " if table else "") + "This check has not looked which function that is.", text)
            self.assertEqual("Which function the loader takes for it, and from which file, is not checked." in text, table)

    def test_a_function_behind_a_pointer_beside_one_by_name(self):
        x = {"function": "the function whose address stands in x0", "room": 64, "library": False, "calls": [F], "inner": [], "jumps": []}
        said = lambda *names: "\n".join(joint.pointer_lines([x], {"f": (F, (0xD63F0000, RET))}, False, by_name=names))
        self.assertIn("there is a call that meets all conditions, in which the assumptions hold and the function is really reached.", said())
        self.assertIn("there is a call that meets all conditions on the caller, in which the assumptions about these functions hold and the function is reached, if g and h may answer anything on the way. "
                      "NOT SHOWN: that it is also reached when every answer of g and h is as described above.", said("g", "h"))
        self.assertNotIn("really reached", said("g"))

    def test_memory_at_an_exit_after_a_call(self):
        # The claim says less there if a called function may change the library's memory, or may make system calls.
        exits, codes = [{"function": "g", "registers": []}], {"f": (0x1000, (bl(0x1000, 0x3000), 0x14000000 | 0xFFC // 4))}
        said = lambda *more: "\n".join(joint.exit_lines(exits, [dict(name="g", start=0x2000, trap=False)], {("f", 1): ("g", 0x2000)}, codes, lambda at: None, True, *more))
        self.assertIn("is as before, but for the function's stack. The stack pointer", said())
        self.assertIn("is as before, but for the function's stack and the C library's own memory, which strlen may have changed. The stack pointer", said(["strlen"]))
        self.assertIn("which read may have changed. What is assumed above about memory after a call of read (points 1, 5 and 6) counts here, too. The stack", said(["read"], ["read"]))
        self.assertIn("the described memory and the variables hold what", said())
        self.assertIn("the described memory, the variables and `errno` hold what", said((), (), True))
        self.assertTrue(said().startswith("THIS STATEMENT HAS TWO KINDS OF END. For some calls"))
        old, new = "For some calls the function does not come back to its caller: it goes to one of these exits, and the statement ends there. Which calls these are, `value` above says (`.leaves`).", \
            "By `value` a call may come back to its caller, or go to one of these exits, and there the statement ends. This check doesn't show that each of the two really happens. For which calls it is an exit, `value` above says (`.leaves`)."
        self.assertIn(old, said())
        unsure = said(["fail"], ["fail"], False, (), ["fail"], (), False)
        self.assertEqual(unsure, said(["fail"], ["fail"]).replace("KINDS OF END.", "KINDS OF END, besides a call of fail that does not come back.", 1).replace(old, new))
        self.assertEqual(said(["fail"], ["fail"], False, (), ["fail"], (), False, True), unsure.replace("For which calls it", "For which calls, and after which answers of the listed calls, it"))
        self.assertEqual(said(["fail"], ["fail"], False, (), ["fail"], (), False, False, True), unsure.replace("For which calls it", "For which calls, and for which members of `Choice`, it"))
        self.assertEqual(said(["fail"], ["fail"], False, (), ["fail"], (), False, True, True), unsure.replace("For which calls it", "For which calls, for which members of `Choice` and after which answers of the listed calls it"))
        several = "\n".join(joint.exit_lines(exits, [dict(name="g", start=0x2000, trap=False)], {("f", 1): ("g", 0x2000)}, codes, lambda at: None, False, ["malloc"], ["malloc"], False, [{"place": "x0", "size": 0}], (), ["malloc"], False))
        for words in ("each of the two really happens. `value` above says (`.leaves`) for which calls that may happen. For some calls it may leave open whether", "here: in each answer that `value` allows, `gone` in `.leaves` names exactly those blocks.",
                      "here: in each answer that `value` allows, `fresh` in `.leaves` names exactly those, each with its size."):
            self.assertIn(words, several)
        self.assertNotIn("For some calls the function does not", several)
        self.assertNotIn("given back", said(["free"], ["free"]))
        lines = said(["free"], ["free"], False, [{"place": "x0", "size": 0}])
        for line in "may already be given back here: `gone` in `.leaves` names exactly those blocks", "NOTHING IS SAID ABOUT THE BYTES OF SUCH A BLOCK, also where the statement describes memory in it":
            self.assertIn(line, lines)
        self.assertNotIn("`fresh`", lines)
        self.assertIn("New blocks from malloc can still be given out here: `fresh` in `.leaves` names exactly those, each with its size. The caller doesn't get them", said(["malloc"], ["malloc"], False, (), (), ["malloc"]))
        self.assertNotIn("returned NULL", said(["malloc"], ["malloc"], False, [{"place": "x0", "size": 0}], (), ["malloc"]))
        lines = said(["renew"], ["renew"], False, (), (), ["renew"], True, True, False, False, (), "the function", ["renew"])
        self.assertIn("If renew returned NULL, it left the old block as it was: still given out, with the contents that it had then (assumed: see the paragraph on renew). If this function had made that block, `fresh` in `.leaves` names it, unless the function has given it back or moved it since. If `fresh` has `none` for one of its bytes, nothing", lines)
        self.assertNotIn("`gone`", lines)
        lines = said(["renew"], ["renew"], False, [{"place": "x0", "size": 0}], (), ["renew"], True, True, False, False, (), "the function", ["renew"])
        self.assertIn("may already be gone here, because renew has moved it: `gone` in `.leaves` names exactly those blocks", lines)
        self.assertIn("If the caller had handed it over, `gone` doesn't name it because of this NULL.", lines)
        self.assertNotIn("may already be given back", lines)
        self.assertIn("which malloc may have changed, and new blocks from malloc, also those given back, which the function itself may have changed, too. ", said(["malloc"], ["malloc"], False, (), (), ["malloc"]))
        for system in (), ("read",):
            with self.subTest(system=system):
                lines = "\n".join(check.limits(joint.CLAIM, ["read"], True, False, (), system, ["g"]))
                self.assertIn("to the return, with this result, or to g, with what the statement says there" + (", whatever read answers" if system else "."), lines)
                self.assertNotIn("or to", "\n".join(check.limits(joint.CLAIM, ["read"], True, False, (), system)).split("It does not say that every run")[0])
                for exits, before in ((), "with this result"), (["g"], "or to g, with what the statement says there"):                          # A called function that may end the program.
                    plain, one, two = ("\n".join(check.limits(joint.CLAIM, ["read"], True, False, (), system, exits, ends)) for ends in ((), ["fail"], ["fail", "halt"]))
                    self.assertIn(f"{before}, or to a call of fail that does not come back" + (", whatever read answers" if system else "."), one)
                    self.assertEqual(one.replace(", or to a call of fail that does not come back", "", 1), plain)
                    self.assertEqual(two.replace("fail or halt", "fail", 1), one)

    def test_an_exit_by_a_call(self):
        words = (0xB4000040, RET, bl(TEXT + 8, self.G))
        code, said, facts = self.asked("--exit", "g", words=words)
        self.assertEqual((code, facts["exits"]), (0, [{"name": "g", "start": self.G, "trap": False}]), said)
        for line in ("instruction 2 of f calls it (BL).", "After a call (BL) the code behind the BL runs"):
            self.assertIn(line, said)
        self.assertNotIn("(B)", said)
        lines, target = paths.write(self.dir / "p.elf", "f", [], self.dir, exits=["g"])
        self.assertRegex(target.read_text(encoding="utf-8"), r"\bpath1\b")
        self.assertTrue(any(line.startswith(f"exit at 2: a call (BL) of g at {self.G:#x}, where the statement may end. This step comes from Joint.Rest.leaveCall") for line in lines), lines)

    def test_a_set_of_answers_and_an_exit_that_tells_nothing(self):
        _, said, _ = self.asked("--exit", "g", told=(("g", []),), found={"one_answer": False})
        self.assertIn("it may leave open whether the function returns or ends here", said)
        self.assertIn("the statement tells no register", said)

    def test_without_exits_nothing_is_said(self):
        _, said, facts = self.asked(words=(ADD, RET), told=())
        self.assertEqual(facts["exits"], [])
        self.assertNotIn("EXIT", said)

    def test_refused_before_lean(self):
        cbz_out = (0xB4000000 | (0x200 // 4) << 5, RET)
        for why, options, how in ((r"a call of g\. .*or, if the statement ends there, --exit g", (), {}),
                                  (r"--exit h: no jump to it and no call of it in f", ("--exit", "h"), {"words": (ADD, RET)}),
                                  (r"g is given with --exit and with --callee, --never, --library or --assumed", ("--exit", "g", "--never", "g"), {}),
                                  (r"g is given with --exit and with --callee, --never, --library or --assumed", ("--exit", "g", "--library", "g"), {}),
                                  (r"--exit g is given twice", ("--exit", "g", "--exit", "g"), {}),
                                  (r"--exit __stack_chk_fail: the stack guard has its own way", ("--exit", "__stack_chk_fail"), {}),
                                  (r"g is given with --exit and with --callee, --never, --library or --assumed", ("--exit", "g", "--callee", "g"), {}),
                                  (r"g is given with --exit and with --callee, --never, --library or --assumed", ("--exit", "g", "--assumed", "g"), {}),
                                  (r"instruction 0: a branch with a condition leads to g", ("--exit", "g"), {"words": cbz_out}),
                                  (r"--exit needs --joint", ("--exit", "g"), {"joint_": ()})):
            with self.subTest(why):
                code, said, _ = self.asked(*options, **how)
                self.assertIsNone(code)
                self.assertRegex(said, why)

    def test_an_exit_must_stand_where_the_file_has_it(self):
        with mock.patch.object(listing, "in_memory", side_effect=ValueError("g: another load segment replaces this code")) as asked:
            code, why, _ = self.asked("--exit", "g")
        self.assertEqual((code, why), (None, "ERROR: --exit g: g: another load segment replaces this code"))
        self.assertEqual({c.args[3:] for c in asked.call_args_list}, {("g", self.G, False)})
        with mock.patch.object(stubs, "inside", return_value=None):
            self.assertIn(f"--exit g: at {self.G:#x} stands the stub of another function", self.asked("--exit", "g")[1])

    def test_the_judge_must_answer_for_every_exit(self):
        for told in ((), (("h", []),), (("g", []), ("g", []))):
            _, said, _ = self.asked("--exit", "g", told=told)
            self.assertIn("NOT CHECKED: the judging program did not answer for everything that was asked", said)

    CBZ, LAST = 0xB4000040, lambda self, to: (0xB4000040, RET, bl(F + 8, to))          # cbz x0, 2; ret; bl TO

    def moved(self, data, *options, told=(("g", [[0, 64]]),), found={}):
        """As `asked`, for a file that is loaded at any address."""
        elf = self.dir / "p.so"
        elf.write_bytes(data)
        (self.dir / "OpenDoor/f").mkdir(parents=True, exist_ok=True)
        for part in check.PARTS:
            (self.dir / f"OpenDoor/f/{part}.lean").write_text("-- nothing\n")
        with contextlib.suppress(ValueError, TypeError, SystemExit):
            exits = naming.exits(data, [x for option, x in zip(options, options[1:]) if option == "--exit" and " at " in x]) or ["g", "strlen"]
            (self.dir / "OpenDoor/f.lean").write_text(listing.describe(elf, "f", exits=exits)[1])
        answer = ANSWER | {"variables": [], "joint": FOUND | {"rooms": [], "counted": False, "exits": [{"function": n, "registers": rs} for n, rs in told]} | found}
        argv, out = ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean", "--joint", *options], io.StringIO()
        with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                code, said = check.main(), out.getvalue()
            except SystemExit as stop:
                return None, str(stop), None
        judge = [c.args for c in run.call_args_list if judges(c.args[0])]
        return code, said, json.loads(next(x for x in judge[-1] if str(x).startswith("joint:"))[6:])

    def test_a_file_at_any_address(self):
        for words, name, at in ((self.LAST(G), "g", G), ((self.CBZ, RET, 0x14000000 | (G - F - 8) // 4), "g", G), (self.LAST(LEN_STUB), "strlen", LEN_STUB)):
            with self.subTest(name):
                code, said, facts = self.moved(file(words), "--exit", name, told=((name, [[0, 64]]),))
                self.assertEqual((code, facts and facts["moved"], facts and facts["exits"]), (0, True, [{"name": name, "start": at, "trap": False}]), said)
                self.assertIn(f"EXIT 0: {name} at base + {at:#x}. The kernel has compared this address with the statement", said)
                (self.assertIn if name == "strlen" else self.assertNotIn)(f"jump to the address in the slot base + {LEN_SLOT:#x}. The file names there: strlen", said)
                self.assertNotIn("If this pointer leads to", said)
        self.assertIn("--exit strlen: the loader fills the slot 0x10000830 of strlen at the first call, and it doesn't lead to the linker's table before that", self.moved(file(self.LAST(LEN_STUB), now=False), "--exit", "strlen")[1])
        self.assertIn("--exit h: no jump to it and no call of it in f", self.moved(file((ADD, RET)), "--exit", "h")[1])

    def test_an_exit_without_a_symbol(self):
        def nameless(words):
            data = bytearray(file(words))
            begin, = struct.unpack_from("<Q", data, 0x28)
            table, room = struct.unpack_from("<QQ", data, begin + 2 * 64 + 24)
            for at in range(table, table + room, 24):
                if struct.unpack_from("<Q", data, at + 8)[0] == G:
                    struct.pack_into("<H", data, at + 6, 0)                 # No longer defined in this file.
            return bytes(data)
        for words, how in ((self.LAST(G), "calls it (BL)"), ((self.CBZ, RET, 0x14000000 | (G - F - 8) // 4), "jumps there (B)")):
            with self.subTest(how):
                self.assertIn(f"give --exit 'NAME at {G:#x}'", self.moved(nameless(words))[1])
                code, said, facts = self.moved(nameless(words), "--exit", f"stop at {G:#x}", told=(("stop", [[0, 64]]),))
                self.assertEqual((code, facts and facts["exits"]), (0, [{"name": "stop", "start": G, "trap": False}]), said)
                for line in (f"EXIT 0: stop at base + {G:#x}. The kernel has compared", how, f"A person chose the name stop and the address {G:#x}. No symbol table confirms this choice",
                             "That stop never comes back is the word of this person", "What happens there is not said."):
                    self.assertIn(line, said)
                self.assertNotIn("comes from its symbol table", said.split("EXIT 0")[1].split("PROVED for a call")[0])
        last = nameless(self.LAST(G))
        for why, data, text in ((r"abort is the name of a function of the C or C\+\+ library, and nothing in the file says that it stands at", last, f"abort at {G:#x}"),
                                ("_Unwind_Resume is the name of a function of the C", last, f"_Unwind_Resume at {G:#x}"),
                                ("belongs to g. Use the function's name instead of an address", file(self.LAST(G)), f"stop at {G:#x}"),
                                (r"belongs to g\. Use", file(self.LAST(G)), f"stop at {G + 4:#x}"),
                                ("the file has something else named f", last, f"f at {G:#x}"),
                                ("is not a multiple of 4", last, f"stop at {G + 2:#x}"),
                                (r"stands the stub of strlen\. Give --exit strlen", file(self.LAST(LEN_STUB)), f"stop at {LEN_STUB:#x}"),
                                ("an address without a function name in this file", last, f"stop at {G + 4:#x}"),
                                ("write NAME, or 'NAME at 0xADDRESS'", last, f"stop from {G:#x}")):
            with self.subTest(text=text, why=why):
                self.assertRegex(self.moved(data, "--exit", text)[1], why)
        once = "each name and each address only once"
        self.assertIn(once, self.moved(last, "--exit", f"stop at {G:#x}", "--exit", f"halt at {G:#x}")[1])
        for first, second in ((f"stop at {G:#x}", f"stop at {G + 4:#x}"), ("stop", f"stop at {G:#x}"), (f"stop at {G:#x}", "stop")):        # One name for two places.
            self.assertIn(once, self.moved(last, "--exit", first, "--exit", second)[1])
        for option, other, why in (("--assumed", f"help at {G + 4:#x}", "help is given with --assumed and once more|help is given with --exit and with"), ("--callee", "help", "help is given with --exit and with"),
                                   ("--library", "help", "help is given with --exit and with"), ("--never", "help", "help is given with --exit and with")):
            self.assertRegex(self.moved(last, "--exit", f"help at {G:#x}", option, other)[1], why)
        # `helper` is imported, and its stub is called; the person gives the same name to another address.
        both = nameless((self.CBZ, bl(F + 4, LEN_STUB), bl(F + 8, G))).replace(b"\0strlen\0", b"\0helper\0")
        self.assertIn("helper is also the name of a stub. Choose another name for --exit", self.moved(both, "--exit", f"helper at {G:#x}")[1])
        self.assertIn(f"{G:#x} is given with --exit and with --assumed", self.moved(last, "--exit", f"stop at {G:#x}", "--assumed", f"halt at {G:#x}")[1])
        with mock.patch("tools.open_door.exceptions.pieces", return_value=[(G - 8, G + 8, True)]):
            self.assertIn("lies inside the piece of code from", self.moved(last, "--exit", f"stop at {G:#x}")[1])
        with mock.patch("tools.open_door.exceptions.pieces", side_effect=ValueError("broken")):
            self.assertIn("The file's unwind table can't be read (broken)", self.moved(last, "--exit", f"stop at {G:#x}", told=(("stop", [[0, 64]]),))[1])

    def test_an_exit_through_a_stub_that_the_loader_fills_at_the_first_call(self):
        """The statement ends in front of the stub. So the header needs no `slots`, and the answer must not say that the function itself is reached."""
        late, now = "This file is not linked with -z now. If this is the first call of strlen, the loader's own code runs behind the stub and before strlen.", []
        for make, word in ((late_file, self.assertIn), (file, self.assertNotIn)):
            with self.subTest(make.__name__):
                code, said, facts = self.moved(make(self.LAST(LEN_STUB)), "--exit", "strlen", told=(("strlen", [[0, 64]]),))
                self.assertEqual((code, facts and facts["exits"], facts and facts["far"]), (0, [{"name": "strlen", "start": LEN_STUB, "trap": False}], []), said)
                word(late, said)
                word("the function comes to the first instruction of the stub for strlen, which has not run. ", said)
                self.assertNotIn("GLIBC'S LOADER", said)
                now.append(facts)
        self.assertEqual(*now)          # The judge gets the same question.

    def test_a_call_that_no_way_reaches(self):
        """f returns or jumps to g, an exit. Behind that stands a call of strlen, as in a `catch` block of g++."""
        cbz, last = lambda over: 0xB4 << 24 | over << 5, 0x14000000 | (G - F - 8) // 4
        words = (cbz(2), RET, last, bl(F + 12, LEN_STUB), RET)
        code, said, facts = self.moved(file(words), "--exit", "g", told=(("g", [[0, 64]]),))
        self.assertEqual((code, facts and facts["far"]), (0, []), said)
        self.assertIn("NOT REACHED: f has a call of strlen at instruction 3. No way through the code leads there from the first instruction. Nothing here speaks of what happens there.", said)
        self.assertNotIn("LEFT OUT", said)
        self.assertIn("a call of strlen", self.moved(file((cbz(2), cbz(2), *words[2:])), "--exit", "g")[1])         # One way leads there.

    def test_a_stub_of_another_function(self):
        """The symbol table names `g` at the stub, but the loader fills its slot for strlen."""
        with mock.patch.object(shifted.File, "entries", return_value={LEN_STUB: {"g"}}):
            self.assertIn(f"--exit g: at {LEN_STUB:#x} stands the stub of another function", self.moved(file((self.CBZ, RET, 0x14000000 | (LEN_STUB - F - 8) // 4)), "--exit", "g")[1])

    def test_the_code_before_an_exit_runs(self):
        """What leads only to a call given with --never may take any address. What leads to an exit may not: this code runs."""
        elf = self.dir / "p.so"
        elf.write_bytes(file((0xB4000040, RET, adrp(1, (COUNT >> 12) - (F >> 12)), 0x91000021 | (COUNT & 0xfff) << 10, bl(F + 16, LEN_STUB))))
        paths.write(elf, "f", [], self.dir, never=["strlen"])
        for step in (lambda: paths.write(elf, "f", [], self.dir, exits=["strlen"]), lambda: listing.describe(elf, "f", exits=["strlen"])):
            with self.assertRaisesRegex((SystemExit, ValueError), r"instruction 2 of f takes an address in the program file \(ADR or ADRP\)"):
                step()

    def test_beside_new_blocks_at_any_address(self):
        why = "In a program that can be loaded at any address, --exit is not supported yet beside malloc, calloc, realloc, reallocarray or free of the C library"
        for one in ("malloc", "calloc", "realloc", "free"):
            with self.subTest(one), self.assertRaisesRegex(SystemExit, why):
                joint.only_open(True, (), [one], (), ["g"])
            self.assertIn(why, self.moved(file(self.LAST(G)), "--exit", "g", "--library", one)[1])
            joint.only_open(False, (), [one], (), ["g"])
        joint.only_open(True, (), ["strlen"], (), ["g"])
        judge = Path(joint.__file__).with_name("judge.lean").read_text(encoding="utf-8")
        self.assertEqual(judge.count(why), 1)

    def test_an_exit_and_a_function_behind_a_pointer(self):
        lines = lambda moved, behind: "\n".join(joint.exit_lines([{"function": "g", "registers": []}], [dict(name="g", start=G)], {("f", 2): ("g", G)}, {"f": (F, self.LAST(G))}, lambda at: None, True, moved=moved, behind_pointer=behind, whose="f"))
        who = "the function whose address stands in x1"
        for moved in (True, False):
            self.assertIn("  The function whose address stands in x1 is assumed to come back. If this pointer leads to g and g doesn't come back, this assumption is false, and the result says nothing about such a call of f.", lines(moved, [who]))
            self.assertNotIn("If this pointer leads to", lines(moved, []))

    def test_the_way_to_an_exit(self):
        elf = self.dir / "p.elf"
        elf.write_bytes(test_shared_libraries.program(self.CODE))
        lines, target = paths.write(elf, "f", [], self.dir, exits=["g"])
        text = target.read_text(encoding="utf-8")
        self.assertRegex(text, r"\bpath1\b")
        self.assertNotIn("LEFT OUT", "\n".join(lines))
        self.assertTrue(any("to the jump into g at 2" in line for line in lines), lines)
        self.assertTrue(any(line.startswith(f"exit at 2: a jump into g at {self.G:#x}, where the statement may end.") for line in lines), lines)
        self.assertNotRegex(paths.write(elf, "f", [], self.dir, never=["g"])[1].read_text(encoding="utf-8"), r"\bpath1\b")

    def test_paths_goes_on_with_the_same_exits(self):
        elf, said = self.dir / "p.elf", io.StringIO()
        elf.write_bytes(test_shared_libraries.program(self.CODE))
        with mock.patch.object(sys, "argv", ["paths", "--elf", str(elf), "--function", "f", "--exit", "g", "--out", str(self.dir)]), contextlib.redirect_stdout(said):
            paths.main()
        self.assertRegex(said.getvalue(), r"tools\.open_door\.check .* --exit g --joint\n")

    def test_two_names_and_the_compared_code(self):
        codes = {"f": (0x1000, (RET,) * 4)}
        with self.assertRaisesRegex(SystemExit, "--exit g: it lies inside f, whose code is compared"):
            joint.exits_of(["g"], {("f", 0): ("g", 0x1008)}, codes)
        with self.assertRaisesRegex(SystemExit, "--exit h: g is another name of the same address"):
            joint.exits_of(["g", "h"], {("f", 0): ("g", 0x2000), ("f", 1): ("h", 0x2000)}, codes)
        self.assertEqual(joint.exits_of(["h", "g"], {("f", 0): ("g", 0x2000), ("f", 1): ("h", 0x3000)}, codes), [dict(name="h", start=0x3000, trap=False), dict(name="g", start=0x2000, trap=False)])


class Settings(unittest.TestCase):
    """The control register of the floating-point unit."""
    ARRAY = DATA + 0x840

    def program(self, words, start=G, short=False, size=8):
        """`g` has these words, and the loader runs the function at `start` first."""
        data = bytearray(file(relocations=() if short else ((self.ARRAY, RELATIVE, 0, start),), tags=tuple(zip(fpcr.ARRAYS[0], (self.ARRAY, size)))))
        struct.pack_into(f"<{len(words)}I", data, G, *words)
        if short:
            place = next(p + self.ARRAY - at for at, length, _, p, _ in shifted.File(bytes(data)).loads if at <= self.ARRAY < at + length)
            struct.pack_into("<Q", data, place, start)
        return shifted.File(bytes(data))

    def test_a_start_function_that_sets_it(self):
        for short in (False, True):
            file = self.program((MSR | 0, RET), short=short)
            self.assertEqual(fpcr.places(file), (["g"], []))
            with self.assertRaisesRegex(SystemExit, r"the start code of this file \(g\) sets the floating-point control register.*-ffast-math"):
                fpcr.lines(file)

    def test_a_function_that_sets_it_for_a_moment(self):
        for file in (self.program((MRS | 1, MSR | 1)), self.program((MSR | 3, RET), start=F)):       # One reads it, too; the other is no start function.
            self.assertEqual(fpcr.places(file), ([], ["g"]))
            self.assertIn("probably only for a moment: g.", fpcr.lines(file)[-1])

    def test_a_start_function_without_a_name(self):
        file = self.program((ADD, MSR | 0), start=G + 4)
        self.assertEqual(fpcr.places(file)[0], [f"the function at {G + 4:#x}"])

    def test_the_condition_is_always_said(self):
        line, = fpcr.lines(self.program((ADD, RET)))
        self.assertIn("The theorem holds only if the control register of the floating-point unit (FPCR) is 0", line)
        self.assertIn("This command does not check that nothing has changed it", line)

    def test_only_for_a_statement_about_floating_point(self):
        case = Joint()
        case.setUp()
        self.addCleanup(case.doCleanups)
        data = bytearray(self.program((MSR | 0, RET)).data)
        for vectors, refused in (("float", True), ("used", False), ("kept", False)):
            said, _ = case.asked(data=bytes(data), found={"vectors": vectors})
            self.assertEqual("sets the floating-point control register" in said, refused, vectors)
            self.assertNotIn("FLOATING POINT.", said)
        self.assertIn("FLOATING POINT.", case.asked(found={"vectors": "float"})[0])


def binders(text, name):
    """The names of the arguments that the structure `name` declares in this Lean text, in their order."""
    text = text[text.index(f"\nstructure {name} "):]
    found, depth, start = [], 0, 0
    for i, c in enumerate(text):
        if c in "({[":
            depth += 1
            if depth == 1:
                start = i + 1
        elif c in ")}]":
            depth -= 1
            if depth == 0:
                found += text[start:i].split(":", 1)[0].split()
        elif c == ":" and depth == 0:
            return found
    raise ValueError(name)


class TheClaimsArguments(unittest.TestCase):
    """The judge refuses each certificate if `CertifiedJoint` has an argument that it doesn't know. Nothing false gets through then, but nothing right either."""
    def test_the_judge_knows_each_argument_of_the_claim(self):
        root = Path(joint.__file__).resolve().parents[2]
        claim = (root / "CertiFFI/Card/Entry/CallSafety/JointClaim.lean").read_text(encoding="utf-8")
        judge = (root / "tools/open_door/judge.lean").read_text(encoding="utf-8")
        after = judge[judge.index("let names := params env certifiedJoint\n"):]
        known = re.findall(r"`(\w+)", after[after.index("#["):after.index("]")])
        self.assertEqual(known, ["H", *binders(claim, "CertifiedJoint")])       # `H` is a variable of the file.
        self.assertIn("steps", known)

    def test_a_new_argument_is_seen(self):
        self.assertEqual(binders("\nstructure C {A : Type} (b c : Nat -> (A)) (d : A := fun (x : A) => x) : Prop where\n  e : A", "C"), ["A", "b", "c", "d"])


class FixedGuard(unittest.TestCase):
    """The whole command for a static program with fixed addresses whose function reads the stack guard. Lean is played."""
    NEVER = ("--joint", "--never", "__stack_chk_fail")

    def asked(self, *options, places=(), constants=(), **how):
        with tempfile.TemporaryDirectory() as folder:
            case, elf, out = Path(folder).resolve(), Path(folder).resolve() / "p.elf", io.StringIO()
            elf.write_bytes(test_stack_guard.static_guard(**how))
            (case / "OpenDoor/f").mkdir(parents=True)
            for part in check.PARTS:
                (case / f"OpenDoor/f/{part}.lean").write_text("-- nothing\n")
            (case / "OpenDoor/f.lean").write_text(listing.describe(elf, "f", never=["__stack_chk_fail"], **({"places": list(places)} if places else {}), **({"asked": list(constants)} if constants else {}))[1])
            answer = ANSWER | {"variables": [True] * len(places), "joint": FOUND | {"rooms": []}}
            argv = ["check", "--elf", str(elf), "--function", "f", "--dir", str(case), "--lean", "lean", *(options or self.NEVER)]
            with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
                try:
                    return check.main(), out.getvalue(), [c.args for c in run.call_args_list if judges(c.args[0])]
                except SystemExit as stop:
                    return None, str(stop), []

    def test_the_judge_gets_the_place(self):
        code, said, judge = self.asked()
        self.assertEqual(code, 0, said)
        facts = json.loads(next(x for x in judge[-1] if str(x).startswith("joint:"))[6:])
        self.assertEqual((facts["slot"], facts["moved"]), (test_stack_guard.SLOT_AT, False))
        for line in (*stack_guard.fixed_lines("f", test_stack_guard.SLOT_AT, test_stack_guard.GUARD_AT, True, False, ["f"]), "LEFT OUT: "):
            self.assertIn(line, said)
        for line in ("base +", "relocation, for __stack_chk_guard", "FOR EVERY LOAD ADDRESS"):
            self.assertNotIn(line, said)

    def test_refused_before_lean(self):
        guard, slot = test_stack_guard.GUARD_AT, test_stack_guard.SLOT_AT
        for why, how in (("has no symbol __stack_chk_guard", {"symbols": ()}), ("has 2 places", {"slots": ((slot, guard), (slot - 8, guard))}), ("does not lie in the part that is closed for writing after the start", {"relro": 0}),
                         ("that uses shared libraries is not supported yet", {"loader": True})):
            code, said, judge = self.asked(**how)
            self.assertEqual((code, judge), (None, []), said)
            self.assertIn(why, said)
        code, said, judge = self.asked(*self.NEVER, "--variable", f"count={guard:#x}:8", places=[f"count={guard:#x}:8"])
        self.assertEqual((code, judge), (None, []), said)
        self.assertRegex(said, "count")

if __name__ == "__main__":
    unittest.main()
