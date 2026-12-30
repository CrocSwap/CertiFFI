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

from . import check, fpcr, joint, listing, paths, shifted, stubs, test_shared_libraries
from .test_check import compiler, judges, without_lean
from .test_joint_files import COUNT, DATA, F, G, LEN_SLOT, LEN_STUB, file
from .test_shared_libraries import STUB, STUB_WORDS
from .test_shifted import ADD, RET, TEXT, bl
from .test_stack_guard import JUMP_SLOT, RELATIVE

MRS, MSR = fpcr.READ, fpcr.WRITE
# What dev has open. The tests here are about check.py with all of it; which part a version really opens stands in judge.lean, and tricks_open.py tries that.
ALL = {"fixed", "anywhere", "code", "reaches", "signs", "data", "links", "points", "lands", "vars", "guard", "assumed", "exits", "blocks", "arrays", "written", "nullable", "coded", "inputs", "meet", "free18",
       "kept", "answer", "results", "vectors", "listed", "structs", "handed", "handed.unless", "handed.computed", "handed.array", "handed.each", "structs.more", "structs.is", "structs.endsAt", "structs.until", "structs.texts", "structs.gone", "arrays.before", 
       "arrays.after", "arrays.stored", "arrays.belowSP", "arrays.wide", "arrays.stop", "arrays.limit", "arrays.more", "length.fixed", "length.reg", "length.endAt", "length.sum", "length.stored", 
       "length.computed", "length.upTo", "length.given", "length.asMany", "length.anywhere", "answer.void", "answer.bits", "answer.wide", "answer.input", "answer.elementAt", "answer.found", 
       "answer.both", "answer.either", "assumed.more", "assumed.jumps", "assumed.inner", "assumed.behind", "assumed.described", "assumed.system", "choice", "errno", "described.errno", "described.vars", "described.blocks", "described.arrays", "described.float", "described.library", "described.inputs", "described.answer", "described.allowed", 
       "use.read", "use.update", "use.fill", "changed.fixed", "changed.reg", "changed.sum", "changed.computed", "changed.asMany", "counted.reg",
       "known.strlen", "known.strcmp", "known.strchr", "known.memcmp", "known.memmove", "known.memcpy", "known.memset", "known.errnoLocation", "known.free", "known.malloc", "known.calloc", "gives"}


def setUpModule():
    without_lean()
    patch = mock.patch.object(joint, "opened", return_value=ALL)
    patch.start()
    unittest.addModuleCleanup(patch.stop)


READ_OPENED = joint.opened
TOLD = {"function": "g", "memory": [], "variables": [], "double": False, "library": True}
FOUND = {"points": [], "lands": [], "errno": False, "errnoOf": [], "vectors": "kept", "one_answer": True, "counted": True, "unlisted": [], "system": [], "rooms": [{"function": "strlen", "room": 512}], "structs": [], "exits": [], "pointers": [], "described": [], "any_choice": False, "stack": "fun c x => 544", "max_stack": "544"}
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
        found = {"errnoOf": [[who, "any"] for who in given]} | found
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
                                                               "registers": {"calls": [], "inner": [], "jumps": []}, "codes": [[F, 5], [G, 2]], "loose": [], "guarded": False, "exits": [], "own": []})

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
        self.refused("only when it is called for the first time.*Link the program with -z now|Its code is not in this file", data=file(now=False))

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
        self.assertIn("ATTENTION: --any-address is given, but no file says `coded`", said)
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
        for word in (0xA9400400, 0xF9000000, 0xF8408401):          # ldp x0, x1, [x0]; str x0, [x0]; ldr x1, [x0], #8
            with self.subTest(word=hex(word)):
                self.refused("instruction 0 of g: the joint claim allows this only for a plain load", *OPTIONS, "--any-address", "g:0", data=file(g=(word, RET)), loose={"g": [0]})

    def test_the_plain_loads_are_those_of_the_claim(self):
        claim = (Path(joint.__file__).resolve().parents[2] / "CertiFFI/Card/Entry/CallSafety/JointClaim.lean").read_text(encoding="utf-8")
        body = claim[claim.index("def plainLoad"):]
        self.assertEqual(re.findall(r"\.(\w+) _", body[:body.index("=> true")]), list(joint.PLAIN_LOADS))
        self.assertLessEqual(set(joint.PLAIN_LOADS), set(listing.ANY_ADDRESS))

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
        for name in ("getpriority", "setpriority", "epoll_ctl"):
            self.assertNotIn("OWN MEMORY", "".join(joint.system_lines(name, 64, False, True, True)))
            text = "\n".join(joint.system_lines(name, 64, False, True, True))
            self.assertNotIn("author", text.replace("The author chose this number", ""))
            self.assertIn(joint.LISTED[name][1], text)
            self.assertEqual("machine code of musl 6e18672e and of glibc 2.39" in text, name != "epoll_ctl")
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
        self.assertIn("Nobody has looked whether g makes system calls", said)

    def test_functions_that_no_description_fits(self):
        for name, why in (("execve", "does not come back"), ("_exit", "does not come back"), ("__stack_chk_fail", "does not come back"), ("__assert_fail", "does not come back"), ("fork@plt", "come back twice"), ("_setjmp", "come back twice"),
                          ("__libc_fork", "come back twice"), ("daemon", "come back twice"), ("errx", "does not come back"), ("dlclose", "which memory the program has"), ("pthread_create@GLIBC_2.34", "second thread"), ("mmap64", "which memory the program has"), ("munmap", "which memory"), ("malloc", "hands out a new block .*give --library malloc"), ("realloc", "hands out or takes back blocks"),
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
                     "This is a CONDITION ON THE CALLER", "It may change memory of the C library", "for every choice of the models", "free or malloc of glibc",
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
        for line in ("ASSUMED, NOT PROVED: The function whose address stands at [x0 + 8] does what its description", "IT MAY MAKE SYSTEM CALLS", "may change: 64. The author chose this number", "This is a CONDITION ON THE CALLER", "SYSTEM CALLS. Say this in your answer"):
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
        first, = [line for line in said.splitlines() if line.startswith("CHECKED")]
        self.assertIn("It holds only if the address of g stands in x1 at the call, and if the pages of g are not guarded: see the conditions below.", first)
        for line in (f"CONDITION ON THE CALLER: at the call, the address of g (the load address plus {G:#x}) stands in x1. For a call with any other pointer there this result says NOTHING.",
                     f"  instruction 0 of g (the load address plus {G:#x})", "An installed copy may be built in another way.", "mprotect with PROT_BTI", "The list does not say that a run comes to each of these places.",
                     "the theorems of the library about interrupted runs don't apply", "It may land at instruction 0 of g."):
            self.assertIn(line, said)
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
        with self.assertRaisesRegex(SystemExit, "no words for blocks of the kind node"):
            lines({"kind": "node", "list": 0})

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
        with self.assertRaisesRegex(SystemExit, "not opened yet"):
            joint.refuse_unfit(["realloc"])

    def test_words_for_new_blocks(self):
        for who, size in (("malloc", "x0 says"), ("calloc", "x0 times x1 says")):
            said = joint.new_lines(who, 512, True)
            self.assertEqual([x[:5] for x in said[1:]], [f"  {n}. " for n in range(1, 9)])
            self.assertEqual(len(said), len(joint.system_lines(who, 512, True)))
            for words in (f"NOT PROVED: {who} does what the claim says of `{who}`", "it answers NULL, and nothing has changed", f"at least as many bytes as {size}", "IT MAY MAKE SYSTEM CALLS", "It can answer NULL", "may change: 512"):
                self.assertIn(words, "\n".join(said))
            for words in ("The author of the proof wrote this description", "New memory from this function can't be used"):
                self.assertNotIn(words, "\n".join(said))
        self.assertEqual(joint.fresh_lines([]), [])
        said = "\n".join(joint.fresh_lines(["malloc"], None, {"malloc": 3}))
        for words in ("NEW MEMORY, from malloc.", "a multiple of 16", "is unknown", "THE NEW MEMORY IS THERE AT ONCE: assumed", "THE HEAP IS IN ORDER", "names exactly the new blocks that are still given out at the end", "Example.gives_malloc", "at 1 of 3 places where malloc is called"):
            self.assertIn(words, said)
        for words in ("holds zeros", "ONE ALLOCATOR"):
            self.assertNotIn(words, said)
        said = "\n".join(joint.fresh_lines(["malloc", "calloc"], {"function": "free", "argument": 0}, {"malloc": 1, "calloc": 1}))
        for words in ("holds zeros", "ONE ALLOCATOR: assumed is that malloc, calloc and free belong together", "Example.gives_calloc", "at 1 of 1 place where"):
            self.assertIn(words, said)

    def test_null_or_a_block(self):
        self.assertIn("does not say that NULL comes only when no memory was to be had", joint.several_line(["malloc"]))
        self.assertNotIn("NULL", joint.several_line([]))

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

    def test_what_is_open(self):
        real, names = READ_OPENED(), ALL
        self.assertLessEqual({"code", "assumed", "arrays", "known.strlen", "fixed"}, real)
        self.assertLessEqual(real, ALL)
        self.assertFalse(real & {"assumed.outside", "assumed.keeps", "lists", "nodes", "described.fpcr", "use.scratch", "changed.upTo", "changed.endAt", "changed.anywhere", "changed.given", "changed.stored", "counted.stored"})
        strlen = [dict(name="strlen", contract="strlen", jumps=[8], inner=[8])]
        everything = dict(moved=True, variables=["count"], constants=["tab"], callees=["g"], signs=True, slot=8, functions=strlen)
        nothing = dict(moved=False, variables=[], constants=[], callees=[], signs=False, slot=None, functions=[])
        joint.refuse_closed(**everything)
        for name, how in (("anywhere", {"moved": True}), ("fixed", {}), ("vars", {"variables": ["count"]}), ("data", {"constants": ["tab"]}), ("reaches", {"callees": ["g"]}), ("signs", {"signs": True}), ("guard", {"slot": 0}),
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
        text = "\n".join(joint.far_lines(two, [{"function": n, "room": 0} for n in ("strlen", "adjust")], {("f", i): stubs.Inside(x["name"], x["start"], False) for i, x in enumerate(two)}, {"f": (F, [0, RET])}))
        self.assertIn("neither in the function nor in strlen or adjust: no interrupt", text)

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
            self.assertIn("a function with a stack guard in a program with fixed addresses is not supported yet", said)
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
        self.assertEqual(facts["exits"], [{"name": "g", "start": self.G}])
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

    def test_memory_at_an_exit_after_a_call(self):
        # The claim says less there if a called function may change the library's memory, or may make system calls.
        exits, codes = [{"function": "g", "registers": []}], {"f": (0x1000, (bl(0x1000, 0x3000), 0x14000000 | 0xFFC // 4))}
        said = lambda *more: "\n".join(joint.exit_lines(exits, [dict(name="g", start=0x2000)], {("f", 1): ("g", 0x2000)}, codes, lambda at: None, True, *more))
        self.assertIn("is as before, but for the function's stack. The stack pointer", said())
        self.assertIn("is as before, but for the function's stack and the C library's own memory, which strlen may have changed. The stack pointer", said(["strlen"]))
        self.assertIn("which read may have changed. What is assumed above about memory after a call of read (points 1, 5 and 6) counts here, too. The stack", said(["read"], ["read"]))
        self.assertIn("the described memory and the variables hold what", said())
        self.assertIn("the described memory, the variables and `errno` hold what", said((), (), True))
        self.assertNotIn("given back", said(["free"], ["free"]))
        lines = said(["free"], ["free"], False, [{"place": "x0", "size": 0}])
        for line in "may already be given back here: `gone` in `.leaves` names exactly those blocks", "NOTHING IS SAID ABOUT THE BYTES OF SUCH A BLOCK, also where the statement describes memory in it":
            self.assertIn(line, lines)
        for system in (), ("read",):
            with self.subTest(system=system):
                lines = "\n".join(check.limits(joint.CLAIM, ["read"], True, False, (), system, ["g"]))
                self.assertIn("to the return, with this result, or to g, with what the statement says there" + (", whatever read answers" if system else "."), lines)
                self.assertNotIn("or to", "\n".join(check.limits(joint.CLAIM, ["read"], True, False, (), system)).split("It does not say that every run")[0])

    def test_an_exit_by_a_call(self):
        words = (0xB4000040, RET, bl(TEXT + 8, self.G))
        code, said, facts = self.asked("--exit", "g", words=words)
        self.assertEqual((code, facts["exits"]), (0, [{"name": "g", "start": self.G}]), said)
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

    def test_a_file_at_any_address(self):
        elf = self.dir / "p.so"
        elf.write_bytes(file())
        for command, module in (["check", "--dir", str(self.dir), "--joint"], check), (["paths", "--out", str(self.dir)], paths), (["listing", "--out", str(self.dir)], listing):
            said = io.StringIO()
            with self.subTest(command[0]), mock.patch.object(sys, "argv", [*command, "--elf", str(elf), "--function", "f", "--exit", "g"]), contextlib.redirect_stdout(said), contextlib.redirect_stderr(said):
                try:
                    self.assertTrue(module.main())          # `listing` says it and gives an exit code.
                except SystemExit as stop:
                    print(stop)
                self.assertIn("--exit is not supported yet for a program that can be loaded at any address", said.getvalue())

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
        self.assertEqual(joint.exits_of(["h", "g"], {("f", 0): ("g", 0x2000), ("f", 1): ("h", 0x3000)}, codes), [dict(name="h", start=0x3000), dict(name="g", start=0x2000)])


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


if __name__ == "__main__":
    unittest.main()
