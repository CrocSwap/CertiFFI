# SPDX-License-Identifier: Apache-2.0
"""Tests of `check` for the joint claim, without Lean: what the judge is given, what the answer says, what is refused first. The judge's own trials: tricks_joint.py."""
import contextlib
import io
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, fpcr, joint, listing, shifted, stubs, test_shared_libraries
from .test_check import compiler, judges, without_lean
from .test_joint_files import COUNT, DATA, F, G, LEN_SLOT, LEN_STUB, file
from .test_shared_libraries import STUB, STUB_WORDS
from .test_shifted import ADD, RET, TEXT, bl
from .test_stack_guard import JUMP_SLOT, RELATIVE

MRS, MSR = fpcr.READ, fpcr.WRITE
# What dev has open. The tests here are about check.py with all of it; which part a version really opens stands in judge.lean, and tricks_open.py tries that.
ALL = {"fixed", "anywhere", "code", "reaches", "signs", "data", "links", "vars", "guard", "assumed", "blocks", "arrays", "written", "nullable", "coded", "inputs", "meet", "free18", 
       "kept", "answer", "results", "vectors", "listed", "arrays.before", "arrays.after", "arrays.stored", "arrays.belowSP", "arrays.wide", "arrays.stop", "arrays.limit", "arrays.more", 
       "length.fixed", "length.reg", "length.endAt", "length.sum", "length.stored", "length.computed", "length.upTo", "length.given", "length.asMany", "length.anywhere", "answer.void", 
       "answer.bits", "answer.wide", "answer.input", "answer.elementAt", "answer.found", "answer.both", "answer.either", "assumed.more", "assumed.jumps", "assumed.inner", "assumed.behind", 
       "choice", "described.library", "described.inputs", "described.answer", "described.allowed", "known.strlen", "known.strcmp", "known.strchr", "known.memcmp", "known.memmove", "known.memcpy", 
       "known.memset", "known.errnoLocation"}


def setUpModule():
    without_lean()
    patch = mock.patch.object(joint, "opened", return_value=ALL)
    patch.start()
    unittest.addModuleCleanup(patch.stop)


READ_OPENED = joint.opened
FOUND = {"vectors": "kept", "one_answer": True, "counted": True, "unlisted": [], "rooms": [{"function": "strlen", "room": 512}], "pointers": [], "any_choice": False, "stack": "fun c x => 544", "max_stack": "544"}
ANSWER = {"claim": joint.CLAIM, "statement": "S", "example": "E", "example_name": "OpenDoor.f.Example.runs", "definitions": [], "meanings": [], "axioms": ["propext"], "may_leave_out": {}, "variables": [True]}
OPTIONS = ("--library", "strlen", "--callee", "g", "--variable", "count")


class Joint(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()

    def asked(self, *options, data=None, found={}, answer={}, text=None):
        """(what check prints or why it stops, the arguments of the judge). Lean is played."""
        elf = self.dir / "p.so"
        elf.write_bytes(data or file())
        for fn in ("f", "g"):
            (self.dir / "OpenDoor" / fn).mkdir(parents=True, exist_ok=True)
            for part in check.PARTS:
                (self.dir / "OpenDoor" / fn / f"{part}.lean").write_text("-- nothing\n")
            with contextlib.suppress(ValueError, TypeError):
                (self.dir / "OpenDoor" / f"{fn}.lean").write_text(text or listing.describe(elf, fn, places=["count"])[1])
        out, self.code = io.StringIO(), None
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
                                                               "registers": {"calls": [], "inner": [], "jumps": []}})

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
        self.refused("--assumed is not supported", *OPTIONS, "--assumed", "h")
        self.refused("no call of it", *OPTIONS, "--library", "memcpy")

    def test_a_function_that_is_bound_at_its_first_call(self):
        self.refused("only when it is called for the first time.*Link the program with -z now|Its code is not in this file", data=file(now=False))

    def test_a_function_without_a_contract(self):
        symbols = [("__stack_chk_guard", 0x11, 8), ("__stack_chk_fail", 0x12, 0), ("puts", 0x12, 0), ("maybe", 0x22, 0)]
        self.refused("--library puts: the library has contracts for strlen, ", "--library", "puts", "--callee", "g", "--variable", "count", data=file(symbols=symbols))

    def test_a_listing_of_another_file(self):
        self.refused("is not what `listing` writes for this program file", text="-- another\n")

    def test_where_calls_and_jumps_stand(self):
        class Stub:
            name, at = "strlen", LEN_STUB
        jump = lambda pc: bl(pc, LEN_STUB) & 0x7fffffff
        codes = {"f": (F, [bl(F, LEN_STUB), bl(F + 4, G), jump(F + 8)]), "g": (G, [bl(G, LEN_STUB), ADD, jump(G + 8)])}
        self.assertEqual(joint.far(codes, {("f", 0): Stub}), [dict(name="strlen", contract="strlen", start=LEN_STUB, calls=[F, G], inner=[G + 8], jumps=[F + 8])])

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
        said, judge = self.asked("--joint", "--callee", "g", data=data, found={"rooms": [], "pointers": [behind], "any_choice": True}, answer={"variables": []})
        self.assertEqual(self.code, check.CONDITIONAL, said)
        given, = [x for x in judge if str(x).startswith("joint:")]
        self.assertEqual(json.loads(given[6:])["registers"], {"calls": [F, F + 8], "inner": [], "jumps": [F + 12]})
        for line in (f"CHECKED, CONDITIONAL on {one}, NOT A PASS", f"ASSUMED, NOT PROVED: {one} does what its description", "Reached at instruction 0 of f, instruction 3 of f (by a jump at its end).",
                     "This is a CONDITION ON THE CALLER", "It may change memory of the C library", "for every choice of the models", "free or malloc of glibc",
                     "Instruction 2 of f calls or jumps to an address in a register, and the statement assumes nothing about it."):
            self.assertIn(line, said)
        # Without --joint an older claim is asked for, and none has room for that in a file that is loaded at any address.
        self.assertRegex(self.asked("--callee", "g", data=data)[0], "instruction 0 of f calls a function or jumps through a register")
        # A place that the judge names and that is no such instruction.
        self.assertIn("did not answer for everything", self.asked("--joint", "--callee", "g", data=data, found={"rooms": [], "pointers": [behind | {"calls": [F + 4]}]}, answer={"variables": []})[0])

    def test_only_plain_jumps_through_a_register(self):
        for word, plain in ((0xD63F0000, True), (0xD61F03C0, True), (0xD63F03E0, False), (0xD61F03E0, False), (0xD65F03C0, False), (0xD63F0800 | 31, False), (0xD71F0800, False), (0xD73F0801, False), (0xD69F03E0, False)):
            self.assertEqual(shifted.through_register(word), plain, hex(word))
            if not plain and word != RET:
                self.refused("calls a function or jumps through a register|has no name for an instruction", "--joint", "--callee", "g", data=file((word, bl(TEXT + 4, G), RET)))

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

    def test_what_is_open(self):
        real, names = READ_OPENED(), ALL
        self.assertLessEqual({"code", "assumed", "arrays", "known.strlen", "fixed"}, real)
        self.assertLessEqual(real, ALL)
        self.assertFalse(ALL & {"assumed.outside", "assumed.keeps", "points", "errno", "exits", "structs", "lists", "nodes", "described.errno", "described.fpcr"})
        strlen = [dict(name="strlen", contract="strlen", jumps=[8], inner=[8])]
        everything = dict(moved=True, variables=["count"], constants=["tab"], callees=["g"], signs=True, slot=8, functions=strlen)
        nothing = dict(moved=False, variables=[], constants=[], callees=[], signs=False, slot=None, functions=[])
        joint.refuse_closed(**everything)
        for name, how in (("anywhere", {"moved": True}), ("fixed", {}), ("vars", {"variables": ["count"]}), ("data", {"constants": ["tab"]}), ("reaches", {"callees": ["g"]}), ("signs", {"signs": True}), ("guard", {"slot": 0}),
                          ("assumed.jumps", {"functions": [strlen[0] | {"inner": []}]}), ("assumed.inner", {"functions": [strlen[0] | {"jumps": []}]}), ("known.strlen", {"functions": [strlen[0] | {"jumps": [], "inner": []}]})):
            with mock.patch.object(joint, "opened", return_value=names - {name}), self.assertRaisesRegex(SystemExit, rf"not opened yet for .*\({name}\)"):
                joint.refuse_closed(**nothing | how)

    def test_vector_registers(self):
        self.assertEqual(joint.vector_lines("kept", []), [])
        self.assertIn("strlen may change them", "\n".join(joint.vector_lines("kept", ["strlen"])))
        self.assertIn("The theorem does not say what v0 holds", "\n".join(joint.vector_lines("used", [])))
        self.assertNotIn("does not say what v0 holds", "\n".join(joint.vector_lines("float", [])))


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

    def test_a_function_of_the_file(self):
        found = self.inside(["g"], TEXT + 0x200)
        self.assertEqual((found.name, found.at, found.chosen, found.slot), ("g", TEXT + 0x200, False, None))
        self.assertIsNone(self.inside(["strlen"], TEXT + 0x200))
        with self.assertRaisesRegex(ValueError, "g and strlen are names of one address"):
            self.inside(["g", "strlen"], TEXT + 0x200, more=[("strlen", TEXT + 0x200, (ADD, RET))])

    def test_what_the_answer_says_about_it(self):
        for chosen, words in ((False, "has a function with this name. The name comes from the symbol table of this file. Nobody has compared it with the code."), (True, "stub of an IFUNC with this name: the program picks the code when it starts")):
            text = "\n".join(joint.far_lines([dict(name="strlen", contract="strlen", start=G, calls=[F], inner=[], jumps=[])], [{"function": "strlen", "room": 512}],
                                             {("f", 0): stubs.Inside("strlen", G, chosen)}, {"f": (F, [0, RET])}))
            self.assertIn(words, text)
            self.assertNotIn("LD_PRELOAD", text)
            self.assertNotIn("the slot", text)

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


if __name__ == "__main__":
    unittest.main()
