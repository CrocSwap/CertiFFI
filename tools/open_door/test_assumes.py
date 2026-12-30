# SPDX-License-Identifier: Apache-2.0
"""Functions that are assumed by a description and a model: what `memory` writes, what `check` asks for and says. Only the last
test runs Lean, if RB_LEAN and RB_LEAN_PATH are set as for test_read_back. What judge.lean refuses is not shown here."""
import contextlib
import io
import json
import os
import pathlib
import re
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from tools.open_door import check, listing, memory, memory_ways, test_memory_ways
from tools.open_door.test_check import compiler, deps, laid
from tools.open_door.test_memory_ways import CALL, COUNT, RET, heads
from tools.open_door.test_open_door import PC
from tools.open_door.test_check import judges, without_lean  # noqa: E402

PLAIN, CALLER = COUNT % "", COUNT % "" + "\n  stack 16 assumes zero_count"
BL = PC + 4 * (len(CALL["zero_count"]) + 2)


def setUpModule():
    without_lean()


class Assumes(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = pathlib.Path(folder.name).resolve()

    def lay(self, words=CALL, assumed=(("zero_count", PLAIN),)):
        elf = self.dir / "f.elf"
        elf.write_bytes(laid(words))
        for name, source in assumed:
            place = self.dir / "OpenDoor" / name
            place.mkdir(parents=True, exist_ok=True)
            (place / "Memory.lean").write_text(memory.Writer(name, memory.read(source), source, memory.RULES, assumed=True).text(), encoding="utf-8")
            (place / "Model.lean").write_text("-- a model\n", encoding="utf-8")
        return elf

    def caller(self, source=CALLER, words=CALL, assumed=(("zero_count", PLAIN),), cuts=()):
        elf, m = self.lay(words, assumed), memory.read(source)
        ways = memory_ways.maker(elf, "reset_count", list(cuts), self.dir, m.calls, m.assumes)
        writer = memory.Writer("reset_count", m, source, memory.RULES)
        writer.assumes = ways.assumes
        return writer.text(ways)

    def refused(self, part, *args, **more):
        with self.assertRaises((Exception, SystemExit)) as stop:
            self.caller(*args, **more)
        self.assertIn(part, str(stop.exception))

    def test_the_file_of_an_assumed_function_says_nothing_about_its_code(self):
        text = memory.Writer("zero_count", memory.read(PLAIN), PLAIN, memory.RULES, assumed=True).text()
        for word in ("OpenDoor.zero_count.Paths", "def Claim", "\ntheorem ", "listing", "import OpenDoor"):
            self.assertNotIn(word, text)
        for word in ("def view", "def back", "def allowed", "def value", "abbrev inputs : List RegBits := []"):
            self.assertIn(word, text)
        lines, known = memory.compared("zero_count", text, "assumed")
        self.assertEqual(2, len(lines))
        self.assertIn("value", known)
        for changed in (text.replace("U32 @ 4", "U32 @ 8", 1), text.replace("def allowed", "def Allowed", 1), text + "\ntheorem more : True := trivial\n"):
            with self.assertRaises(SystemExit):
                memory.compared("zero_count", changed, "assumed")

    def test_the_claim_names_address_calls_and_model(self):
        text = self.caller()
        self.assertIn(f"def zero_count_ : Assumed := ⟨{PC:#x}, 0, [{BL:#x}], OpenDoor.zero_count.blocks,", text)
        self.assertIn("OpenDoor.zero_count.value OpenDoor.zero_count.model⟩", text)
        self.assertIn("WorksWith [zero_count_] 0 [] code [] blocks arrays [] [] true 18 (.void) [] allowed (fun _ _ _ => 16) none (value model)", text)
        self.assertIn("import OpenDoor.zero_count.Model", text)
        call = " ".join(re.search(r"theorem call2 .*?:= by$", text, re.S | re.M)[0].split())
        self.assertNotIn("callee", call)
        for word in ("t.g", "below", "Block.base"):
            self.assertNotIn(word, call + heads(text)["way0"] + heads(text)["way1"])

    def test_the_points_of_a_caller_are_well_formed(self):
        """`Library.Reached … t` is a premise. Once its arrow was missing: `… t` and `t.sp = …` stood together as `tt.sp = …`, and Lean refused the file."""
        points = re.findall(r"^def From\d+ .*\n  (∀ .*)$", self.caller(), re.M)
        self.assertGreater(len(points), 1)
        for point in points:
            self.assertRegex(point, r"^∀ \(t : StateSnap\), Library\.Reached plan E \(InAreas \(touched s m0\)\) library s \(site image \d+\) t → t\.sp = ")

    def test_nothing_is_said_about_x18_and_x30_behind_the_call(self):
        self.assertRegex(self.caller(), r"def From3 [^\n]*\n[^\n]*KeptBut \[18, 29, 30\]")

    def test_check_compares_the_file_of_the_caller(self):
        text = self.caller()
        found = memory_ways.assumed_calls(self.dir / "f.elf", "reset_count", self.dir, ["zero_count"])[2]
        self.assertEqual(["zero_count"], memory.assumes_of(text))
        self.assertTrue(memory.compared("reset_count", text, found))
        for old, new in ((f"[{BL:#x}]", "[]"), (f"⟨{PC:#x}, 0,", f"⟨{PC + 4:#x}, 0,"), ("WorksWith [zero_count_]", "WorksWith []")):
            with self.assertRaises(SystemExit):
                memory.compared("reset_count", text.replace(old, new, 1), found)

    def test_all_calls_of_one_function(self):
        words = {"zero_count": CALL["zero_count"], "reset_count": (
            0xA9BE7BFD, 0x910003FD, 0xF9000BF3, 0xAA0003F3, ("bl", "zero_count"), 0xAA1303E0, ("bl", "zero_count"), 0xF9400BF3, 0xA8C27BFD, RET)}
        text = self.caller(CALLER.replace("stack 16", "stack 32"), words)
        first = PC + 4 * len(CALL["zero_count"])
        self.assertIn(f"[{first + 16:#x}, {first + 24:#x}]", text)

    def test_a_value_of_its_own_on_the_stack_is_refused(self):
        Own = test_memory_ways.OwnValueTests
        for words in (Own.ONE, Own.SUB):
            self.refused("the function keeps a value of its own on the stack here, and zero_count is only assumed. Both together are not supported yet",
                         Own.RETURNS.replace("calls", "assumes") % 32, {"zero_count": CALL["zero_count"], "reset_count": tuple(words)})

    def test_a_value_of_its_own_in_a_loop_before_the_call_is_refused(self):
        # sub sp, sp, #32; stp x29, x30, [sp, #16]; str x1, [sp, #8]; mov x2, #0; L: add x2, x2, #1; ldr x3, [sp, #8]; cmp x2, x3; b.lo L; bl zero_count;
        # ldp x29, x30, [sp, #16]; add sp, sp, #32; mov x0, #0; ret. The value is dead at the call
        words = {"zero_count": CALL["zero_count"], "reset_count": (0xD10083FF, 0xA9017BFD, 0xF90007E1, 0xD2800002, 0x91000442, 0xF94007E3, 0xEB03005F, 0x54FFFFA3,
                 ("bl", "zero_count"), 0xA9417BFD, 0x910083FF, 0xD2800000, RET)}
        self.refused("the function keeps a value of its own on the stack here, and zero_count is only assumed",
                     test_memory_ways.OwnValueTests.RETURNS.replace("calls", "assumes") % 32, words, cuts=[4])

    def test_what_is_refused(self):
        self.refused("write its Memory.lean first", assumed=())
        self.refused("not supported together yet", CALLER.replace("assumes", "calls zero_count assumes").replace("assumes zero_count", "assumes other"))
        for before in ((), (0xD503201F,)):
            self.refused(f"instruction {len(before)}: a jump into zero_count at the end", words={**CALL, "reset_count": (*before, 0x14000000 | -(len(CALL["zero_count"]) + len(before)) & 0x3FFFFFF)})
        self.refused("name it in the description", words={**CALL, "other": (RET,), "reset_count": (*CALL["reset_count"][:3], ("bl", "other"), *CALL["reset_count"][3:])})
        for source, part in ((PLAIN + "\n  stack 16 calls other", "Leave out `calls` and `assumes`"),
                             ("memory (d : roArray U64 @ x0 length 3) returns void", "gets an array is not supported"),
                             (PLAIN + " constants tab : U32 length 4", "`constants` are not supported")):
            with self.assertRaises(SystemExit) as stop:
                memory.assumable("g", memory.read(source))
            self.assertIn(part, str(stop.exception))

    # --- check
    def checked(self, *options, words=CALL, model="def OpenDoor.zero_count.model : T :=\n  fun m => m", **answer):
        text = self.caller(words=words)
        elf = self.dir / "f.elf"
        place = self.dir / "OpenDoor" / "reset_count"
        place.mkdir(exist_ok=True)
        (place / "Memory.lean").write_text(text, encoding="utf-8")
        for part in check.PARTS:
            (place / f"{part}.lean").write_text("-- nothing\n")
        (self.dir / "OpenDoor" / "reset_count.lean").write_text(check.written(elf, "reset_count")[0])
        whole = {"claim": check.CLAIMS + "Memory.CertifiedWith", "statement": "S", "example": "E", "definitions": [], "axioms": [], "shown_by": "but_assumed",
                 "described": [{"function": "zero_count", "address": PC, "stack": 0, "sites": [BL], "model": model}], **answer}
        argv = ["check", "--elf", str(elf), "--function", "reset_count", "--dir", str(self.dir), "--lean", "lean", *options]
        out = io.StringIO()
        with mock.patch.object(check, "run", side_effect=compiler(whole)) as run, \
                mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                self.code = check.main()
            except SystemExit as stop:
                return str(stop), run
        return out.getvalue(), run

    def test_the_pages_of_an_assumed_function_are_looked_at(self):
        with mock.patch.object(listing, "in_memory", side_effect=ValueError("zero_count: another load segment")) as asked:
            said, run = self.checked("--assumed", "zero_count")
        self.assertEqual(said, "ERROR: reset_count: zero_count: another load segment")
        self.assertEqual(asked.call_args.args[-3:], ("zero_count", PC, False))
        run.assert_not_called()

    def test_the_verdict_is_conditional_and_says_what_is_assumed(self):
        text, run = self.checked("--assumed", "zero_count")
        self.assertEqual(check.CONDITIONAL, self.code, text)
        self.assertIn(f"described:zero_count:{PC}:0:void:{BL}", run.call_args_list[-1].args)
        for part in ("CHECKED, CONDITIONAL on zero_count, NOT A PASS. Nobody has proved the assumption about zero_count. If it is false, this result says NOTHING.",
                     "does what OpenDoor.zero_count.model says", "fun m => m", "It makes no system call.", "nothing like `errno` or a counter of its own", "Padding between the fields stays as it was.",
                     "Its answer depends only on the arguments that its description names", "This is a remark, not a check", "This look read 1 function. It shows none of these",
                     "This statement says less than that section. NOT said: that X18, V0 to V7", "which data the assumed functions read. If your function returns a double, a float or a vector, this statement says nothing about that value.",
                     "at least one start state meets the other conditions. That the assumption can hold in such a state isn't shown.",
                     "NOT proved: that a complete state of the machine with them exists, that a run gets there"):
            self.assertIn(part, text)
        self.assertNotIn("start state meets the conditions", text)
        # The description of the assumed function stands there, too, not only its model: once for it, once for the caller.
        self.assertEqual(2, text.count("memory (c : rwStruct Count @ x0) returns void"), text)

    def test_the_caller_is_compiled_alone_against_a_stand_in_for_the_model(self):
        seen, real = [], compiler
        def looked(answer):
            def run(command, folder, file, *more):
                if "-o" in more:
                    left = sorted(str(p.relative_to(folder)) for p in folder.rglob("*.olean"))
                    seen.append((str(file), file.read_text(encoding="utf-8"), any(str(x).startswith("--root=") for x in more), left))
                return real(answer)(command, folder, file, *more)
            return run
        with mock.patch(f"{__name__}.compiler", looked):
            _, run = self.checked("--assumed", "zero_count")
        self.assertEqual(["reset_count.lean", "zero_count/Memory.lean", "zero_count/Model.lean", "reset_count/Memory.lean", "zero_count/Memory.lean", "zero_count/Model.lean",
                          "reset_count/Paths.lean", "reset_count/Memory.lean", "reset_count/Proof.lean", "reset_count/Example.lean"], [f.split("/OpenDoor/")[1] for f, *_ in seen])
        self.assertEqual([False] + [True] * 3 + [False] * 6, [alone for _, _, alone, _ in seen])
        model, caller = seen[2][1], seen[3][1]
        self.assertEqual("module\npublic import OpenDoor.zero_count.Memory\n@[expose] public section\nnamespace OpenDoor.zero_count\naxiom model : Mem → Mem\nend OpenDoor.zero_count\n", model)
        self.assertIn("import OpenDoor.zero_count.Model\n", caller)
        self.assertNotIn("OpenDoor.reset_count.Paths", caller)
        # Nothing of this is left where the files of the author are compiled.
        self.assertEqual(["OpenDoor/reset_count.olean"], seen[4][3])
        alone = [a for a in run.call_args_list[-1].args if str(a).startswith("--alone:")]
        self.assertEqual(["zero_count:Memory", "zero_count:Model", "reset_count:Memory"], [":".join(a.split(":")[1:3]) for a in alone])

    def test_all_parts_of_a_file_compiled_alone_go_together(self):
        """Of a file with `module`, Lean writes three parts. The proofs are in `.olean.private`, so the text must be made while it is there. Then all must go."""
        real, texts, left = compiler, [], []

        def in_parts(answer):
            def run(command, folder, file, *more):
                if "-o" in more:
                    out = pathlib.Path(more[more.index("-o") + 1])
                    if texts and not any(str(x).startswith("--root=") for x in more):
                        left.append(sorted(p.name for p in folder.rglob("Memory.olean*")))
                    for part in (".server", ".private"):
                        out.with_name(out.name + part).write_text("compiled")
                return real(answer)(command, folder, file, *more)
            return run

        def as_text(command, folder, modules, goal):
            goal.write_text("")
            if len(modules) == 1:
                file = folder.joinpath(*modules[0].split("."))
                texts.append(sorted(p.name[len(file.name):] for p in file.parent.glob(file.name + ".olean*")))
        with mock.patch(f"{__name__}.compiler", in_parts), mock.patch.object(check, "as_text", as_text):
            self.checked("--assumed", "zero_count")
        self.assertEqual([[".olean", ".olean.private", ".olean.server"]] * 3, texts)
        self.assertEqual([], left[0])           # The first file of the author behind the descriptions: nothing of them is left.

    def test_the_option_must_name_what_the_description_assumes(self):
        for options in ((), ("--assumed", "other"), ("--assumed", "zero_count", "--assumed", "zero_count")):
            self.assertIn("Give --assumed zero_count", self.checked(*options)[0])
        self.assertIn("doesn't go together", self.checked("--assumed", "zero_count", "--never", "x")[0])

    def test_the_file_of_an_assumed_function_is_compared_to_the_last_character(self):
        self.lay()
        text = (self.dir / "OpenDoor" / "zero_count" / "Memory.lean").read_text(encoding="utf-8")
        lines, more = memory.compared("zero_count", text, "assumed")
        self.assertIn("memory (c : rwStruct Count @ x0) returns void", lines)
        middle = text.index("abbrev blocks")
        for other in (text + "-- more\n", text + "\n", text[:middle] + "-- more\n" + text[middle:], text.rstrip("\n")):
            with self.assertRaises(SystemExit) as stop:
                memory.compared("zero_count", other, "assumed")
            self.assertIn("is not what `memory --assumed` writes", str(stop.exception))

    def test_the_model_may_not_change_how_lean_reads(self):
        for line, part in (("instance : OfNat T 1 := ⟨x⟩", "`instance`"), ('notation "a" => b', "`notation`"), ("@[simp] theorem t : True := trivial", "an attribute")):
            self.lay()
            with self.assertRaises(SystemExit) as stop:
                (self.dir / "OpenDoor" / "zero_count" / "Model.lean").write_text(f"import OpenDoor.zero_count.Memory\n{line}\n", encoding="utf-8")
                check.sources(self.dir, "zero_count", ())
            self.assertIn(part, str(stop.exception))
            self.assertIn("zero_count/Model.lean", str(stop.exception))
            self.assertIn("only definitions and theorems", str(stop.exception))

    def test_only_its_own_model_may_import_the_file_of_an_assumed_function(self):
        self.lay(assumed=(("zero_count", PLAIN), ("other", PLAIN)))
        files = [self.dir / "OpenDoor" / f / f"{part}.lean" for f in ("zero_count", "other") for part in ("Memory", "Model")]
        def ask(of, imports, whole):
            said = lambda command, folder, file, *more: (0, deps(*(imports if file == of else ())))
            of.write_text("".join(f"import {x}\n" for x in imports), encoding="utf-8")
            with mock.patch.object(check, "run", side_effect=said):
                check.only_own(["lean"], self.dir, files, whole)
        both = ("zero_count", "other")
        ask(files[1], ["OpenDoor.zero_count.Memory"], both)
        for of, name, whole in ((files[1], "OpenDoor.other.Memory", both), (files[1], "OpenDoor.zero_count.Memory", ()), (files[3], "OpenDoor.zero_count.Memory", both)):
            with self.assertRaises(SystemExit) as stop:
                ask(of, [name], whole)
            self.assertIn(f"imports {name}", str(stop.exception))

    def test_the_judge_must_answer_for_each(self):
        self.assertIn("did not answer for each function", self.checked("--assumed", "zero_count", described=[])[0])

    def test_the_look_follows_calls_and_never_refuses(self):
        elf = self.lay({"leaf": (0xD4000001, 0xD53BD040, RET), "f": (0xA9BE7BFD, ("bl", "leaf"), 0x90000000, 0xD63F0020, 0xA8C27BFD, RET)}, ())
        text = "\n".join(check.look(elf, "f", 16))
        for part in ("read 2 functions", "A system call", "instruction 0 of leaf", "`errno`", "instruction 1 of leaf", "address of data in the program file", "instruction 2 of f",
                     "through a register", "instruction 3 of f", "add up to 32 bytes along the longest way of calls, and its description allows 16"):
            self.assertIn(part, text)
        self.assertIn("no code that this look can read", check.look(elf, "missing", 0)[0])

    def test_data_that_a_function_keeps_for_itself(self):
        elf = self.lay({"f": (0x90000000, RET)}, ())
        plain, own = check.look(elf, "f", 0)[0], check.look(elf, "f", 0, own_memory=True)[0]
        for said in (plain, own):
            self.assertIn("if data there makes it answer something that the description does not allow", said)
            self.assertTrue(said.endswith(": instruction 0 of f."), said)
        self.assertIn("If it changes data there that the description does not name, or ", plain)
        self.assertIn("The assumption is false if the function changes data there that its description doesn't name and that isn't its OWN MEMORY, see above, or ", own)
        self.assertNotIn("OWN MEMORY", plain)

    def test_the_look_for_system_calls_does_not_enter_functions_that_never_come_back(self):
        from tools.open_door import joint
        svc = 0xD4000001
        elf = self.lay({"leaf": (svc, RET), "__stack_chk_fail": (svc, RET), "f": (("bl", "__stack_chk_fail"), RET), "g": (("bl", "f"), ("bl", "leaf"), RET), "h": (0xD63F0020, RET)}, ())
        self.assertEqual(joint.seen_calls(elf, "f", False), ([], True))
        self.assertEqual(joint.seen_calls(elf, "g", False), (["instruction 0 of leaf"], True))
        self.assertEqual(joint.seen_calls(elf, "h", False), ([], False))
        self.assertIn("The assumption allows that", "\n".join(check.look(elf, "leaf", 0, True)))
        self.assertIn("A system call", "\n".join(check.look(elf, "f", 0)))

    def test_the_look_adds_the_stack_along_the_calls(self):
        PUSH, POP = 0xA9BE7BFD, 0xA8C27BFD                # stp x29, x30, [sp, #-32]! and back
        elf = self.lay({"leaf": (PUSH, POP, RET), "f": (PUSH, ("bl", "leaf"), ("bl", "leaf"), POP, RET), "own": (PUSH, ("bl", "own"), POP, RET)}, ())
        self.assertIn("add up to 64 bytes along the longest way", "\n".join(check.look(elf, "f", 48)))
        self.assertIn("It shows none of these", check.look(elf, "f", 64)[0])
        self.assertIn("comes back to itself", "\n".join(check.look(elf, "own", 4096)))

    def test_what_the_look_knows(self):
        for word, part in ((0x58000040, "address of data in the program file"),                          # ldr x0, pc+8
                           (0xD71F0801, "through a register"), (0xD73F0C20, "through a register"),        # braa x0, x1; blrab x1, x0
                           (0xD63F083F, "through a register"), (0xCB2163FF, "stands in a register"),      # blraaz x1; sub sp, sp, x1
                           (0x3C9E0FE0, "add up to 32 bytes"), (0xF81E0FE0, "add up to 32 bytes"),        # str q0 and str x0, [sp, #-32]!
                           (0x54010000, "code without a name"), (0xB4010000, "code without a name"),      # b.eq, cbz: 8192 bytes ahead
                           (0x37010000, "code without a name")):                                          # tbnz
            said = "\n".join(check.look(self.lay({"f": (word, RET)}, ()), "f", 16))
            self.assertIn(part, said, hex(word))
        for word in (0x54000020, 0xB4000020, 0x37000020, 0xD65F0BFF, 0xD503233F):                         # inside the function; retaa; paciasp
            self.assertIn("It shows none of these", check.look(self.lay({"f": (word, RET)}, ()), "f", 0)[0], hex(word))

    def test_forms2_assumed_or_null_fair_and_unused_message(self):
        from tools.open_door import memory_example
        null_src = COUNT % " or null"
        caller_src = null_src + "\n  stack 16 assumes zero_count"
        elf = self.lay(CALL, (("zero_count", null_src),))
        m = memory.read(caller_src)
        w = memory.Writer("reset_count", m, caller_src, memory.RULES)
        _, _, w.assumes = memory_ways.assumed_calls(elf, "reset_count", self.dir, m.assumes)
        # 02: Example.<c>_fair handles rwStruct or null in both nulls and valid
        fair_text = memory_example.fair(w, "zero_count")
        self.assertIn("nulls _ x _", fair_text)
        self.assertIn("split <;> first | exact valid_free", fair_text)
        # 10b: unused assumes reports `assumes`, not internal `--never`
        self.refused("assumes zero_count: no call of it", caller_src, {"zero_count": CALL["zero_count"], "reset_count": (RET,)}, (("zero_count", null_src),))
        with self.assertRaises(SystemExit) as stop:
            self.caller(caller_src, {"zero_count": CALL["zero_count"], "reset_count": (RET,)}, (("zero_count", null_src),))
        self.assertNotIn("--never", str(stop.exception))


class WhatPeopleAreToldToWrite(unittest.TestCase):
    """`check` must not refuse the Model.lean that `memory --assumed` prints, or the one in the handbook, copied as they stand."""
    def test_the_heads_of_model_files(self):
        page = (check.ROOT / "docs/by-hand/assumed-functions.md").read_text(encoding="utf-8")
        with tempfile.TemporaryDirectory() as name:
            folder, said = pathlib.Path(name).resolve(), io.StringIO()
            (folder / "zero.mem").write_text(PLAIN, encoding="utf-8")
            with contextlib.redirect_stdout(said), mock.patch.object(sys, "argv", ["memory", "--function", "zero_count", "--memory", str(folder / "zero.mem"), "--out", str(folder), "--assumed"]):
                memory.main()
            printed = said.getvalue().split("/Model.lean:\n")[1].split("Nobody checks it")[0]
            shown = page.split("Model.lean`")[1].split("```lean\n")[1].split("```")[0]
            for text in (printed, shown):
                self.assertIn("public import OpenDoor.zero_count.Memory", text)
                self.assertIn("def model :", text)
                (folder / "OpenDoor/zero_count/Model.lean").write_text(text, encoding="utf-8")
                check.sources(folder, "zero_count", ())
                (folder / "OpenDoor/zero_count/Model.lean").write_text(text.replace("@[expose]", "  @[expose]"), encoding="utf-8")
                with self.assertRaisesRegex(SystemExit, "contains an attribute"):
                    check.sources(folder, "zero_count", ())


@unittest.skipUnless(os.environ.get("RB_LEAN") and os.environ.get("RB_LEAN_PATH"), "needs Lean")
class LeanAccepts(unittest.TestCase):
    def test_lean_compiles_a_caller_of_an_assumed_function(self):
        """The files as the commands write them: caller, assumed function, a proof by hand and the example."""
        from tools.open_door import tricks_assumed
        with tempfile.TemporaryDirectory() as name:
            folder = pathlib.Path(name).resolve()
            _, files = tricks_assumed.write(None, folder, False)
            self.assertIn(folder / "OpenDoor/reset_count/Memory.lean", files)
            env = dict(os.environ, LEAN_PATH=f"{folder}:{os.environ['RB_LEAN_PATH']}")
            for file in files:
                done = subprocess.run([os.environ["RB_LEAN"], "-R", str(folder), "-o", str(file.with_suffix(".olean")), str(file)],
                                      env=env, cwd=folder, capture_output=True, text=True)
                self.assertEqual(0, done.returncode, f"{file.relative_to(folder)}: {(done.stdout + done.stderr)[:600]}")


if __name__ == "__main__":
    unittest.main()
