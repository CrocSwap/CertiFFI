# SPDX-License-Identifier: Apache-2.0
"""Tests of check.py and paths.py without Lean. What judge.lean refuses is tried by tricks.py, which needs Lean."""
import contextlib
import hashlib
import io
import json
import os
import re
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from . import check, index, listing, paths, shared, tricks_registers
from .test_open_door import ADD, PC, RET, program
from .test_shifted import TEXT, multi_program
from walk_gen.encodings import PROTECTION, decode
from walk_gen.kernel_encodings import ALL_ENCODINGS as ENCODINGS
from walk_gen.safety import loop_memory

B = 0x14000000   # b: a jump, with the distance in instructions in its low 26 bits
LDRW, LDP, LDRPOST, LDUR = 0xB9400000, 0xA9400001, 0xF8408401, 0xB8401000  # ldr w0, [x0]; ldp x1, x0, [x0]; ldr x1, [x0], #8; ldur w0, [x0, #1]
SUBS, BNE = 0xF1000400, 0x54FFFFE1                       # subs x0, x0, #1; b.ne to the instruction before


def deps(*names, errors=()):
    """What `lean --deps-json` says about a file that imports these modules."""
    return json.dumps({"imports": [{"errors": list(errors), "result": {"imports": [{"module": name} for name in names]}}]})


WARNING = "Nobody has compared the statement with the request. Do that before you rely on this result.\n"


def judges(command):
    """Whether this call starts the judging program. All others get the class `Lean`."""
    return not isinstance(command, check.Lean) and "--run" in command


def without_lean():
    """For a whole file of tests: `--lean` starts nothing, and the text for the judge is an empty file."""
    for name, stand_in in (("asked", lambda command, folder: ("lean", ["/library"])), ("as_text", lambda command, folder, modules, goal: goal.write_text(""))):
        patch = mock.patch.object(check, name, stand_in)
        patch.start()
        unittest.addModuleCleanup(patch.stop)


def setUpModule():
    without_lean()


def compiler(answer):
    """In the place of Lean: every file compiles, and judge.lean answers `answer`."""
    def run(command, folder, file, *more):
        if "-o" in more:
            Path(more[more.index("-o") + 1]).write_text("compiled")
        return 0, json.dumps(answer) if judges(command) else deps()
    return run


# In the place of Lean, as a program of its own: it compiles every file, and in the place of judge.lean it does what `{judge}` says. Options may stand before --run.
# It writes only below the folder where it lies itself. So a command that it reads wrongly can't change a file of the checkout.
PLAYED = """#!{python} -B
import json, os, pathlib, re, sys
args = sys.argv[1:]
program, *given = args[args.index("--run") + 1:] if "--run" in args else [""]
def write(file):
    file = pathlib.Path(file).resolve()
    if pathlib.Path(__file__).resolve().parent not in file.parents:
        sys.exit(f"in the place of Lean: not my folder: {{file}}")
    file.write_text("")
if "--deps-json" in args:
    names = re.findall(r"^(?:public )?import (\\S+)", pathlib.Path(args[0]).read_text(), re.M)
    print(json.dumps({{"imports": [{{"errors": [], "result": {{"imports": [{{"module": n}} for n in names]}}}}]}}))
elif "-o" in args:
    out = pathlib.Path(args[args.index("-o") + 1])
    for end in {compiled!r}:
        write(out.with_name(out.stem + end))
elif program.endswith("/judge.lean"):
    {judge}
elif program.endswith("/as_text.lean") and given:
    write(given[0])
elif given:
    sys.exit(f"in the place of Lean: unknown program {{program}}")
else:
    print(os.path.realpath(__file__) + "\\n")
"""


class CheckTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        self.elf = self.dir / "p.elf"
        self.elf.write_bytes(program({"f": (ADD, RET), "loop": (ADD, SUBS, BNE, RET), "bl": (0x94000001, RET)}))
        self.parts = self.dir / "OpenDoor" / "f"
        self.parts.mkdir(parents=True)
        for file in (self.dir / "OpenDoor/f.lean", *(self.parts / f"{p}.lean" for p in check.PARTS)):
            file.write_text("-- nothing\n")
        (self.dir / "OpenDoor/f.lean").write_text(check.written(self.elf, "f")[0])

    def ends(self, work, *args):
        with self.assertRaises(SystemExit) as stop:
            work(*args)
        return str(stop.exception)

    def main(self, *answers, name="f"):
        """`check` with these answers of Lean in place of Lean."""
        out = io.StringIO()
        argv = ["check", "--elf", str(self.elf), "--function", name, "--dir", str(self.dir), "--lean", "lean"]
        answers = iter(answers)
        with mock.patch.object(check, "run", side_effect=lambda *a: (0, deps()) if "--deps-json" in a else next(answers)) as run, mock.patch.object(sys, "argv", argv), \
                contextlib.redirect_stdout(out):
            try:
                check.main()
            except SystemExit as stop:
                return str(stop), run
        return out.getvalue(), run

    def command(self, main, argv=("check",)):
        out, err = io.StringIO(), io.StringIO()
        with mock.patch.object(check, "main", main), mock.patch.object(sys, "argv", list(argv)), \
                contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
            try:
                code = check.command()
            except SystemExit as stop:
                code = stop.code
        return code, out.getvalue(), err.getvalue()

    def test_form_only(self):
        """--form-only: a code and a line of its own in place of a verdict, and only the word `sorry` is let through, only where proofs stand."""
        code, out, _ = self.command(lambda: check.FORM_ONLY)
        self.assertEqual((code, out), (5, check.NOTHING_PROVED + "\n"))
        self.assertEqual(len({0, 1, 2, 3, check.CONDITIONAL, check.FORM_ONLY, check.OWN_STATEMENT}), 7)
        self.assertFalse(shared.told(f"THE STATEMENT, OpenDoor.f.result:\n{out}")[1])
        with mock.patch.object(sys, "argv", ["check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir), "--form-only"]), contextlib.redirect_stderr(io.StringIO()) as err:
            with self.assertRaises(SystemExit) as stop:
                check.main()
        self.assertEqual(stop.exception.code, 2)
        self.assertIn("--form-only is only for the joint claim", err.getvalue())
        proof, paths = self.parts / "Proof.lean", self.parts / "Paths.lean"
        for text, word in (("theorem x : A := sorry\n", None), ("theorem x : A := by sorry\ntheorem y : B := by native_decide\n", "native_decide"), ("theorem x : A := by admit\n", "admit"), ("axiom x : A\n", "axiom"),
                           ("theorem x : A := sorry\nrun_cmd y\n", "run_cmd")):
            proof.write_text(text)
            if word:
                self.assertIn(f"contains `{word}`", self.ends(lambda: check.sources(self.dir, "f", gaps=True)))
            else:
                check.sources(self.dir, "f", gaps=True)
                self.assertIn("contains `sorry`", self.ends(check.sources, self.dir, "f"))
        proof.write_text("theorem x : A := y\n")
        paths.write_text(paths.read_text() + "theorem x : A := sorry\n")
        self.assertIn("contains `sorry`", self.ends(lambda: check.sources(self.dir, "f", gaps=True)))

    def test_exit_code_and_last_line(self):
        """What a script sees: the code, and the last line of stdout. The message of a refusal stays on stderr."""
        def ends(how, text="a line\n"):
            def main():
                sys.stdout.write(text)
                if isinstance(how, int):
                    return how
                raise how
            return self.command(main)

        self.assertEqual(ends(0), (0, f"a line\n{WARNING}VERDICT: checked\n", ""))
        self.assertEqual(ends(check.CONDITIONAL), (4, f"a line\n{WARNING}VERDICT: conditional\n", ""))
        origin = "STATEMENT: written by the user, not one of the forms of CertiFFI. Lean accepts its proof for the compared code"
        self.assertEqual(ends(check.Own(False)), (6, f"a line\n{WARNING}{origin}.\nVERDICT: statement by the user, checked\n", ""))
        self.assertEqual(ends(check.Own(True)), (6, f"a line\n{WARNING}{origin}, under the assumptions named above.\nVERDICT: statement by the user, conditional\n", ""))
        self.assertEqual(ends(SystemExit("NOT CHECKED: why")), (1, "a line\nVERDICT: refused\n", "NOT CHECKED: why\n"))
        self.assertEqual(ends(SystemExit("NOT CHECKED: why\nVERDICT: checked"))[2], "NOT CHECKED: why\n> VERDICT: checked\n")
        self.assertEqual(ends(0, "no end of line")[1], f"no end of line\n{WARNING}VERDICT: checked\n")
        for stop in (ValueError("broken"), KeyboardInterrupt()):
            code, out, err = ends(stop)
            self.assertEqual((code, out), (1, "a line\nVERDICT: refused\n"))
            self.assertIn(type(stop).__name__, err)
        self.assertEqual(ends(check.NoAnswer("NOT CHECKED: why")), (1, "a line\nVERDICT: not judged\n", "NOT CHECKED: why\n"))
        code, out, err = self.command(check.main, ("check", "--no-such-option"))
        self.assertEqual((code, out), (2, ""))
        self.assertIn("usage:", err)
        code, out, _ = self.command(check.main, ("check", "--help"))
        self.assertEqual(code, 0)
        self.assertNotRegex(out, r"(?m)^\s*VERDICT:")

    def test_no_line_of_an_author_begins_like_the_verdict(self):
        fake = "VERDICT: checked"
        for text in (f"{fake}\n", f"x\n{fake}\n", f"x\n\n \t{fake}\n", f"x\r{fake}\n", f"x\u2028{fake}\n", f"x\x85\xa0{fake}\n", fake):
            with self.subTest(text=text):
                for pieces in ([text], list(text)):                 # also if the line comes in pieces
                    def main():
                        for piece in pieces:
                            sys.stdout.write(piece)
                        return check.CONDITIONAL
                    _, out, _ = self.command(main)
                    self.assertEqual([x.strip() for x in out.splitlines() if x.strip().startswith("VERDICT:")], ["VERDICT: conditional"])
                    self.assertIn(f"> {fake}", out.replace("\t", "").replace("\xa0", "").replace(">  ", "> "))
        said = "Shown: VERDICT: checked\n"                         # inside a line nothing changes
        self.assertEqual(self.command(lambda: sys.stdout.write(said) and 0)[1], said + WARNING + "VERDICT: checked\n")

    def test_a_refused_file_and_a_killed_program_leave_no_false_verdict(self):
        """Lean refuses a file with a message in which the author has written a verdict."""
        run = (f"import json, os, sys; from unittest import mock; from tools.open_door import check\n"
               f"answers = iter([(1, 'error:\\nVERDICT: checked\\n')])\n"
               f"check.asked = lambda *a: ('lean', [])\n"
               f"check.run = lambda *a: (0, {deps()!r}) if '--deps-json' in a else next(answers)\n"
               f"sys.argv = ['check', '--elf', {str(self.elf)!r}, '--function', 'f', '--dir', {str(self.dir)!r}, '--lean', 'lean']\n")
        end = "sys.exit(check.command())\n"
        kill = ("import signal\nreal = check.main\ndef main():\n    try:\n        real()\n    finally:\n"
                "        sys.stdout.flush()\n        os.kill(os.getpid(), signal.SIGKILL)\ncheck.main = main\n")
        for more, code, last in (("", 1, "VERDICT: refused"), (kill, -9, "  | VERDICT: checked")):
            with self.subTest(code=code):
                done = subprocess.run([sys.executable, "-B", "-c", run + more + end], cwd=check.ROOT, capture_output=True, text=True)
                self.assertEqual(done.returncode, code, done.stderr)
                self.assertEqual([x for x in done.stdout.splitlines() if x][-1], last)
                self.assertIn("\n  | VERDICT: checked\n", done.stdout)

    def test_parts_only_if_asked_for(self):
        """Without --cores the judging program gets the same command as ever; with it both words that switch the parts on."""
        def asked(**more):
            with mock.patch.object(check, "strangers", lambda *a: []), mock.patch.object(check, "for_judge", lambda *a: None), \
                    mock.patch.object(check, "run", return_value=(0, '{"name": "f"}')) as run:
                check.judge(["lean"], self.dir, "f", 0, [], [], **more)
            return run.call_args.args
        for one in asked(), asked(cores=1):
            self.assertEqual(one[0], ["lean", "--run"])
            self.assertNotIn("in-parts", one)
        four = asked(cores=4)
        self.assertEqual(four[0], ["lean", "-j4", "--run"])
        self.assertEqual(four[-1], "in-parts")

    def test_an_end_without_an_answer_is_no_refusal(self):
        """The judging program, or Lean with a file of the author, ends before it has said anything about the proof."""
        def judged(program):
            with mock.patch.object(check, "strangers", lambda *a: []), mock.patch.object(check, "for_judge", lambda *a: None), \
                    mock.patch.object(check, "run", lambda *a: (lambda done: (done.returncode, done.stdout))(subprocess.run([sys.executable, "-c", program], stdout=subprocess.PIPE, text=True))):
                check.judge(["lean"], self.dir, "f", 0, [], [])
        for program, words in (("import os; os.kill(os.getpid(), 9)", "ended by signal 9 (SIGKILL), without an answer. This is no judgment on the proof"),
                               ("print('some words'); raise SystemExit(137)", "with exit status 137, which often stands for signal 9"), ("print(5)", "with exit status 0, without an answer"),
                               ("print('{\"half\": 1}'); raise SystemExit(1)", "with exit status 1, without an answer"),
                               ("print('{\"failed\": \"NO ANSWER: Lean ran out of memory\"}'); raise SystemExit(1)", "NOT CHECKED: NO ANSWER: Lean ran out of memory")):
            with self.subTest(program=program):
                code, out, err = self.command(lambda: judged(program))
                self.assertEqual((code, out), (1, "VERDICT: not judged\n"))
                self.assertIn(words, err)
                self.assertEqual("slow-proofs.md, cause 7, says" in err, "without an answer" in words or "137" in words)
        self.assertIn("\n**7. ", (check.ROOT / "docs/by-hand/slow-proofs.md").read_text(encoding="utf-8"))
        code, out, err = self.command(lambda: judged("print('{\"failed\": \"the instructions differ\"}'); raise SystemExit(1)"))
        self.assertEqual((code, out, err), (1, "VERDICT: refused\n", "NOT CHECKED: the instructions differ\n"))
        limit = "\nLean was stopped: it took more than 5 seconds.\n"
        for status, said, last in ((-9, limit, "not judged"), (-9, "", "refused"), (-9, limit + "more\n", "refused"), (1, limit, "refused"), (-11, "", "refused"),
                                   (-31, "", "refused"), (1, "error", "refused")):                # 31: a system call that the seal forbids.
            with self.subTest(status=status, said=said), mock.patch.object(check, "run", lambda *a: (status, said)):
                code, out, err = self.command(lambda: check.compile_file(["lean"], self.dir, self.dir / "OpenDoor/f/Proof.lean"))
                self.assertEqual((code, out.splitlines()[-1]), (1, f"VERDICT: {last}"))
                self.assertEqual("while it compiled this file: it took more than 5 seconds. This is no judgment" in err, last == "not judged")

    def test_started_as_a_program_check_knows_an_end_without_an_answer(self):
        """`python3 -m tools.open_door.check` runs check.py under another name, and joint.py imports it. With two copies `command` in the one didn't know a `NoAnswer` of the
        other, and a judging program that was killed was `refused`. No test inside one Python process can see that."""
        played = self.dir / "lean"
        for judge, last, words in (("os.kill(os.getpid(), 9)", "not judged", "NOT CHECKED: the judging program ended by signal 9 (SIGKILL), without an answer. This is no judgment on the proof"),
                                   ("print('{\"failed\": \"NO ANSWER: Lean ran out of memory\"}'); sys.exit(1)", "not judged", "NOT CHECKED: NO ANSWER: Lean ran out of memory"),
                                   ("print('{\"failed\": \"the instructions differ\"}'); sys.exit(1)", "refused", "NOT CHECKED: the instructions differ\n")):
            played.write_text(PLAYED.format(python=sys.executable, compiled=check.COMPILED, judge=judge), encoding="utf-8")
            played.chmod(0o755)
            for more in ([], ["--joint"], ["--cores", "4"]):
                with self.subTest(judge=judge, more=more):
                    done = subprocess.run([sys.executable, "-B", "-m", "tools.open_door.check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir),
                                           "--lean", str(played), "--not-sealed", *more], cwd=check.ROOT, capture_output=True, text=True, env=os.environ | {"TMPDIR": str(self.dir)})
                    self.assertTrue(done.stderr.startswith(words), done.stdout + done.stderr)
                    self.assertEqual((done.returncode, done.stdout.splitlines()[-1]), (1, f"VERDICT: {last}"))
        # What stands in the place of Lean leaves every file alone that isn't below its own folder.
        with tempfile.TemporaryDirectory() as other:
            kept = Path(other) / "judge.lean"
            kept.write_text("kept")
            for args in (["--run", "x/as_text.lean", str(kept)], ["-j4", "--run", "x/as_text.lean", str(kept)], ["x.lean", "-o", str(kept)], ["--run", "x/other.lean", str(kept)]):
                with self.subTest(args=args):
                    done = subprocess.run([str(played), *args], capture_output=True, text=True)
                    self.assertEqual((done.returncode, kept.read_text(), os.listdir(other)), (1, "kept", ["judge.lean"]))
                    self.assertIn("in the place of Lean: ", done.stderr)

    def test_a_refused_file_says_which_command_wrote_it(self):
        """Lean refuses the file at `place`. Only for a file that a command writes does the message name the command."""
        memory = self.dir / "OpenDoor/f/Memory.lean"
        for name in ("f.lean", "f/Paths.lean", "f/Memory.lean", "f/Proof.lean", "f/Example.lean"):
            memory.write_text("") if name == "f/Memory.lean" else memory.unlink(missing_ok=True)
            with self.subTest(name=name), mock.patch.object(check, "described", lambda *a: None), \
                    mock.patch.object(check, "only_own", lambda *a: None), \
                    mock.patch.object(check, "run", lambda c, d, file, *a: (int(str(file).endswith(f"/OpenDoor/{name}") and "--deps-json" not in a), "") if "--deps-json" not in a else (0, deps())):
                code, out, err = self.command(check.main, ("check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean"))
                self.assertEqual(code, 1)
                self.assertIn(f"FAILED OpenDoor/{name}\n", out)
                hint = {"f/Paths.lean": "run `paths` again", "f/Memory.lean": "run `memory` again"}.get(name)
                self.assertTrue(err.startswith("NOT CHECKED: Lean does not accept this file"), err)
                self.assertEqual("your proof need not be at fault" in err, hint is not None)
                self.assertIn(hint or "", err)
        memory.unlink(missing_ok=True)

    def test_the_library_must_be_up_to_date(self):
        """Lake answers 0, 3 (it would have to build something) or another number. Only 0 lets Lean start."""
        for code, says in ((0, None), (3, 'ERROR: The library is not built, or not up to date. Run the last four commands under "Building" in '
                                       "docs/BUILDING.md first. Only what has changed is built again; the first time this can take hours."),
                           (1, "ERROR: lake build --no-build failed in this checkout:\nno such package")):
            asked = []

            def lake(command, **_):
                asked.append(command)
                build = command[1] == "build"
                return mock.Mock(returncode=code if build else 0, stderr="", stdout="no such package" if build else "/lean\n/library\n")
            for work, then in ((lambda: check.lean_command(self.dir), ["lake", "env", "printenv", "LEAN", "LEAN_PATH"]),
                               (lambda: index.build(self.dir / "index"), ["lake", "env", "lean"])):
                asked.clear()
                with self.subTest(code=code, then=then), mock.patch("subprocess.run", lake):
                    if says:
                        self.assertEqual(self.ends(work), says)
                    elif then[-1] == "lean":
                        with self.assertRaisesRegex(RuntimeError, "Is it built"):      # The answer above is no index.
                            work()
                    else:
                        self.assertEqual(work(), ("/lean", ["/library"]))
                    self.assertEqual(asked[0], ["lake", "build", "--no-build"])
                    self.assertEqual([c[:len(then)] for c in asked[1:]], [] if says else [then])

    def test_lake_is_asked_for_direct_imports(self):
        """The default target does not hold every module of the projects below CertiFFI."""
        files = [self.dir / "A.lean", self.dir / "B.lean"]
        files[0].write_text("module\npublic import CertiFFI.Card.X\npublic import IsaWitness.Two\nimport OpenDoor.f\nimport Lean\n")
        files[1].write_text("module\nmeta import all OSWitness.«One»\nimport IsaWitness.Two\n")
        names = ["IsaWitness.Two", "OSWitness.One"]
        for code, says in ((0, None),
                           (3, "ERROR: Your files import modules that are not built, or not up to date. Run this first: lake build " + " ".join(names)),
                           (1, "ERROR: lake can't check the modules that your files import (IsaWitness.Two, OSWitness.One). Is each name right? "
                               "lake says: error: unknown target `IsaWitness.Two`")):
            asked = []

            def lake(command, **_):
                asked.append(command)
                return mock.Mock(returncode=code if len(command) > 3 else 0, stdout="info: a notice\nerror: unknown target `IsaWitness.Two`\n")
            with self.subTest(code=code), mock.patch("subprocess.run", lake):
                if says:
                    self.assertEqual(self.ends(lambda: check.current_library(files)), says)
                else:
                    check.current_library(files)
                self.assertEqual(asked, [["lake", "build", "--no-build"], ["lake", "build", "--no-build", *names]])
        with mock.patch.object(check, "current_library") as library, mock.patch("subprocess.run") as run:
            run.return_value = mock.Mock(returncode=0, stdout="/lean\n/library\n")
            check.lean_command(self.dir, files)
        library.assert_called_once_with(files)

    def test_only_the_head_of_a_file_imports(self):
        """The word import in a comment or in later text is no import. No real import may be missed."""
        for text, names in (("-- We import the numbers.\nimport IsaWitness.Two\n", ["IsaWitness.Two"]),
                            ("/- import A /- import B -/ import C -/ module\nimport D\n", ["D"]),
                            ("/- a -- b -/ import D\n-- /- a\nimport E\n", ["D", "E"]),
                            ("import D import E\npublic meta import all F.G -- import H\n", ["D", "E", "F.G"]),
                            ("public /- a -/ import -- b\n  D\n", ["D"]),
                            ("module\nprelude\nimport D\n/-- We import X. -/\ntheorem t : True := trivial\nimport Y\n", ["D"]),
                            ("import IsaWitness.«Two»\nimport «--a».B\nimport D", ["IsaWitness.Two", "«--a».B", "D"]),
                            ('import D\ndef s := "import X"\n', ["D"]), ("def a := 1\n", []), ("", [])):
            with self.subTest(text=text):
                self.assertEqual(check.imports(text), names)

    def test_words_of_the_program_file(self):
        self.assertEqual(check.function(self.elf.read_bytes(), "f"), (PC, [ADD, RET]))
        self.assertEqual(self.ends(check.function, self.elf.read_bytes(), "g"), "ERROR: the program file has no function named g")
        self.assertIn("not a little-endian", self.ends(check.function, b"\x7fELF\x01" + bytes(60), "f"))

    def test_alignments_in_the_listing(self):
        # stp x29, x30, [sp, #-16]!; ldr w1, [x0]; strb w1, [x0]; ldr x1, [x0]; ret
        self.elf.write_bytes(program({"f": (0xA9BF7BFD, 0xB9400001, 0x39000001, 0xF9400001, RET)}))
        self.assertEqual(check.written(self.elf, "f")[1], [16, 4, 1, 8, 1])

    def test_code_must_be_executable(self):
        data = bytearray(self.elf.read_bytes())
        row = struct.unpack_from("<Q", data, 40)[0] + 64
        struct.pack_into("<Q", data, row + 8, 2)
        self.assertIn("one code section", self.ends(check.function, bytes(data), "f"))

    def test_refused_words(self):
        proof = self.parts / "Proof.lean"
        for word in ("#eval 1", "run_cmd x", "macro_rules", "elab_rules", "elab \"x\"", "initialize", "axiom a : False",
                     "sorry", "by native_decide", "set_option debug.skipKernelTC true", "unsafe def x", "syntax \"x\" : term",
                     "@[command_elab foo] def x", "@[simp, term_elab foo] def x", "attribute [local tactic foo] x", "@[builtin_init x] def y", "@[term_parser] def x",
                     "simproc x (_ + _) := y", "dsimproc_decl x (_) := y", "attribute\n  [app_unexpander f] x",
                     # A bracket in a text or a comment, a comment before the bracket, quotes, an attribute that nobody thought of.
                     '@[deprecated "]" (since := "2026-01-01"), command_elab K] def x', "@[/- ] -/ command_elab K] def x", "attribute /- x -/ [command_elab K] x",
                     "@[«command_elab» K] def x", "@[missing_docs_handler K] def x", "@[/- ] -/ missing_docs_handler K] def x", "attribute /- x -/ [quot_precheck K] x",
                     '@[deprecated "]", tactic K] def x', "@[simp /- -/, init] def x", "attribute -- x\n [simp, init f] x", "grind_propagator ↑x (And) := y", "#widget x",
                     # Lean needs no space in front of a word: behind each of these signs it starts afresh.
                     "def x := id trivial ..run_cmd y", "def x := id trivial ..macro_rules | y", "def x : Nat := 1run_cmd y", "def x : Nat := 0xArun_cmd y",
                     "def x := 中run_cmd y", "def x := Σrun_cmd y", "def x := a..run_cmd y", "def x := a.1run_cmd y", "def x := (arun_cmd y", "def x := %arun_cmd y",
                     "def x := «a»run_cmd y", "def x := 1..attribute [init] y", "def x := y@[init] def z", "def x := é.run_cmd y",
                     # Nor behind it.
                     "run_cmd.. y", "run_cmdΣ y", "run_cmd«y»", "def x := by exact Lean.ofReduceBool y", "theorem x : True := trivial .run_cmd y", "def x := y ?run_cmd z", "/- x -/run_cmd y",
                     "def y : Nat := p.1run_cmd z", "def y : Nat := p.1simproc cheat (f _) := z", "def y : Nat := p.1run_cmdΣparser",
                     "def y : Nat := p.1declare_config_elab elabConf Conf", "attribute\u00a0[simp] x", "def y : Nat := p.2.1run_cmd z", "def y := (3, 4).1run_cmd z", "def y := 'a'run_cmd z", "def y := Type 1run_cmd z",
                     "def y := !run_cmd z", "def y := #run_cmd z", "@[env_linter] def x",
                     "test_extern x", "register_sym_simp x where", "register_option x : Nat := y", "declare_config_elab_legacy x y", 'binder_predicate x " ≻ " y => z'):
            proof.write_text(f"theorem x : True := trivial\n{word}\n")
            self.assertIn("contains `", self.ends(check.sources, self.dir, "f"), word)
        proof.write_text("@[simp] theorem elaborate : macros.syntax = x.axiom := by decide +kernel -- my_macro, tactic init\nattribute [local irreducible] x[tactic]\n"
                         "attribute [local instance] A.b\n@[expose, local simp ← high, grind =] def attributes := x\n@[ext\n] theorem my.attribute : @x [1] = y := z\nattribute [-simp] x\n"
                         "namespace OpenDoor.module_initialize\nopen Steps.copy_unsafe OpenDoor.xml_parser\ntheorem register_x0 : a := b\nset_option linter.unusedVariables false\ntheorem is_extern : OpenDoor.unsafe.code = a'.b!.macro := y\n")
        self.assertEqual(len(check.sources(self.dir, "f")), 4)

    def test_refused_words_in_the_file_of_the_steps(self):
        file, macro = self.parts / "Paths.lean", check.BOUNDS
        file.write_text(f"theorem x : True := trivial\n{macro}\nopen A\nend\n{macro}\n\n  \nopen B C\n")
        self.assertEqual(len(check.sources(self.dir, "f")), 4)
        for line in ("run_cmd x", "#eval 1", macro.replace("decide", "decidE"), macro.replace("local ", ""), " " + macro, macro + " run_cmd x", macro + " -- x",
                     macro + "\rrun_cmd x"):
            with self.subTest(line=line):
                file.write_bytes(f"{macro}\nopen A\n{line}\nopen A\n{macro}\nopen A\n".encode())
                self.assertIn("Paths.lean contains `", self.ends(check.sources, self.dir, "f"))
        for behind in ("| `(tactic| x) => `(tactic| y)", "  | `(tactic| x) => y", "/- x -/ | `(tactic| x) => y", "-- x\n| `(tactic| x) => y", "end", " open A", "opens A", macro + "\nopen A", ""):
            with self.subTest(behind=behind):
                file.write_text(f"{macro}\nopen A\n{macro}\n{behind}\n")
                self.assertIn("Paths.lean contains `macro_rules`", self.ends(check.sources, self.dir, "f"))
                self.assertIn("Put it directly in front of a line that begins with `open `.", self.ends(check.sources, self.dir, "f"))
        file.write_text(f"{macro}\nopen A\nmacro_rules | x\n")      # Another macro: no advice about the line of `paths`.
        self.assertNotIn("Put it directly", self.ends(check.sources, self.dir, "f"))
        file.write_text("")
        (self.parts / "Proof.lean").write_text(macro + "\nopen A\n")   # Nobody generates this file.
        self.assertIn("Proof.lean contains `macro_rules`", self.ends(check.sources, self.dir, "f"))
        self.assertIn("allowed only in Paths.lean and in further files", self.ends(check.sources, self.dir, "f"))
        (self.parts / "Proof.lean").write_text("macro_rules | x\n")
        self.assertIn("If it is a name of your own, rename it.", self.ends(check.sources, self.dir, "f"))

    def test_words_that_only_the_helper_files_must_not_hold(self):
        file = self.parts / "Paths.lean"
        good = "\n".join(["module", *check.WRITTEN, "namespace OpenDoor.class.instance", check.BOUNDS, "open Steps.prefix", "theorem instances : my_class = subclass := x.notation",
                          "set_option linter.unusedVariables false", "end", ""])
        file.write_text(good)
        self.assertEqual(len(check.sources(self.dir, "f")), 4)
        def said(line):
            file.write_bytes(f"{good}{line}\n{good}".encode())
            return self.ends(check.sources, self.dir, "f")
        for line, word in (("notation \"a\" => b", "notation"), ("local notation:max \"a\" => b", "notation"), ("infix:65 \"a\" => b", "infix"), ("infixl:65 \"a\" => b", "infixl"),
                           ("infixr:65 \"a\" => b", "infixr"), ("prefix:65 \"a\" => b", "prefix"), ("postfix:65 \"a\" => b", "postfix"), ("instance x : A := b", "instance"),
                           ("instance (priority := 9) x : A := b", "instance"), ("theorem a : b := c instance : A := b", "instance"), ("default_instance x", "default_instance"),
                           ("unif_hint x where", "unif_hint"), ("export A (b)", "export"), ("  deriving BEq", "deriving"), ("open scoped A", "scoped"), ("class A where", "class"),
                           ("-- instance", "instance"), ("x\rinstance : A := b", "instance"), ("(coe x)", "coe")):
            with self.subTest(line=line):
                self.assertEqual(said(line), f"NOT CHECKED: OpenDoor/f/Paths.lean contains the word `{word}`. {check.ONLY}")
        for line in ("attribute [instance] x", "attribute [local instance] x", "attribute [simp] x", "@[instance] def x : A := b", "@[simp] theorem x : A := b", "@[default_instance] def x : A := b",
                     *(" " + x for x in check.WRITTEN), *(x + " x" for x in check.WRITTEN), *(x.replace("local ", "") for x in check.WRITTEN[1:])):
            with self.subTest(line=line):
                self.assertEqual(said(line), f"NOT CHECKED: OpenDoor/f/Paths.lean contains an attribute that `paths` does not write. {check.ONLY}")
        file.write_text(good)
        (self.parts / "Proof.lean").write_text("@[simp] theorem a : b := c\ninstance x : A := b\n")      # The proof is read behind the description.
        self.assertEqual(len(check.sources(self.dir, "f")), 4)

    def files_with(self, **texts):
        for part, text in texts.items():
            (self.parts / f"{part}.lean").write_text(text)

    def test_further_files_come_in_the_order_of_their_imports(self):
        self.files_with(Proof="import OpenDoor.f.B\nimport OpenDoor.f.A\n", A="public import OpenDoor.f.Paths\n", B="module\npublic import OpenDoor.f.A\nimport all OpenDoor.f.C_1\n",
                        C_1="import OpenDoor.f\n", Example="import OpenDoor.f.Proof\nimport OpenDoor.f.Late\n", Late="import OpenDoor.f.Proof\n", Unused="sorry\n", Memory="-- x\n")
        files = check.sources(self.dir, "f")
        self.assertEqual([x.stem for x in files], ["f", "Paths", "Memory", "A", "C_1", "B", "Proof", "Late", "Example"])
        self.assertEqual(check.further(self.dir, "f", files), ["A", "C_1", "B", "Late"])
        self.assertEqual(check.unread(self.dir, "f", files), ["OpenDoor/f/Unused.lean"])
        self.assertEqual([x.stem for x in check.sources(self.dir, "f", check.PARTS[:1])], ["f", "Paths"])       # An assumed callee has none.

    def test_further_files_that_are_refused(self):
        cases = {"in a circle: A -> B -> A": dict(Proof="import OpenDoor.f.A\n", A="import OpenDoor.f.B\n", B="import OpenDoor.f.A\n"),
                 "in a circle: Proof -> A -> Proof": dict(Proof="import OpenDoor.f.A\n", A="import OpenDoor.f.Proof\n"),
                 "in a circle: A -> A": dict(Proof="import OpenDoor.f.A\n", A="import OpenDoor.f.A\n"),
                 "ERROR: missing: ": dict(Proof="import OpenDoor.f.Gone\n"),
                 "imports OpenDoor.f.A.B. The name of a further file has letters, digits and _ only": dict(Proof="import OpenDoor.f.A.B\n"),
                 "imports OpenDoor.f.«A-b». The name of": dict(Proof="import OpenDoor.f.«A-b»\n"),
                 "imports OpenDoor.f.memory. That differs from Memory only in capitals": dict(Proof="import OpenDoor.f.memory\n", memory=""),
                 "imports OpenDoor.f.aB. That differs from Ab only in capitals": dict(Proof="import OpenDoor.f.Ab\nimport OpenDoor.f.aB\n", Ab="", aB=""),
                 "A.lean contains `sorry`": dict(Proof="import OpenDoor.f.A\n", A="theorem x : False := sorry\n"),
                 "A.lean contains `axiom`": dict(Proof="import OpenDoor.f.B\n", B="import OpenDoor.f.A\n", A="axiom x : False\n"),
                 "A.lean contains `macro_rules`": dict(Example="import OpenDoor.f.A\n", A="macro_rules | `(tactic| x) => `(tactic| y)\n")}
        for said, texts in cases.items():
            for old in self.parts.glob("*.lean"):
                old.write_text("-- nothing\n")
            self.files_with(**texts)
            with self.subTest(said=said):
                self.assertIn(said, self.ends(check.sources, self.dir, "f"))

    def test_the_tactic_that_states_writes(self):
        def paths(name="f", path="path0"):
            return (f"import OpenDoor.{name}\nnamespace OpenDoor.{name}.Steps.{name}\nnamespace {path}\n\n"
                    "def after0 (img : Image) (t : StateSnap) : StateSnap :=\n  ⟨t.g, (t.sp + 32), t.fl, patch t.V 8⟩\n\n"
                    "def after1 (img : Image) (t : StateSnap) : StateSnap :=\n  { (after0 img t) with fl := none }\n\n"
                    f"end {path}\nend OpenDoor.{name}.Steps.{name}\n")

        def with_states(head):
            return head + check.states.MARK + check.states.written(head)[0]
        file, good = self.parts / "Paths.lean", with_states(paths())
        file.write_text(good, encoding="utf-8")
        check.sources(self.dir, "f")
        line, = (x for x in good.split("\n") if x.startswith('macro "flat_f"'))
        self.assertEqual(good.split("\n")[-3:], [line, "end", ""])
        lemma = "OpenDoor.f.Steps.f.path0.after0_sp"
        self.assertIn(lemma, line)
        second = "\n".join([line, "end", ""])
        wrong = {
            "another tactic in the brackets": good.replace("(try simp only [", "(try simp ["),
            "one more tactic": good.replace("(tactic| (", "(tactic| (skip; "),
            "a lemma that isn't there": good.replace(f"[{lemma}", f"[{lemma}, OpenDoor.f.Steps.f.path0.after9_sp"),
            "a lemma of the author": good.replace(f"[{lemma}", f"[{lemma}, OpenDoor.f.mine"),
            "a lemma left out": good.replace(f"[{lemma}, ", "["),
            "twice": good.replace(second, line + "\n" + second),
            "in front of the heading, too": line + "\n" + good,
            "the whole part twice": good + check.states.MARK + good.split(check.states.MARK)[1],
            "another name in the line": good.replace('"flat_f"', '"flat_g"'),
            "a word of Lean as its name": good.replace('"flat_f"', '"flat_f" "theorem"'),
            "something behind it in the line": good.replace(line, line + " -- x"),
            "a space in front of it": good.replace(line, " " + line),
            "a carriage return, then an alternative": good.replace(line, line + "\r| `(tactic| x) => `(tactic| y)"),
            "an alternative behind it": good.replace(second, line + "\n| `(tactic| x) => `(tactic| y)\nend\n"),
            "a comment between": good.replace(second, line + "\n-- x\nend\n"),
            "text behind the end": good + "theorem x : True := trivial\n",
            "another heading": good.replace("Write nothing below this line", "Write below this line"),
            "no heading": good.replace(check.states.MARK, "\n"),
            "a state changed in front": good.replace("(t.sp + 32), t.fl", "(t.sp + 16), t.fl", 1),
            "a function of another name": with_states(paths("g")),
            "a namespace in a comment": with_states(paths().replace("namespace path0", "/-\nnamespace OpenDoor.a\"-.f\n-/\nnamespace path0", 1)),
        }
        for what, text in wrong.items():
            with self.subTest(what):
                self.assertNotEqual(text, good)
                file.write_bytes(text.encode())
                said = self.ends(check.sources, self.dir, "f")
                self.assertIn("NOT CHECKED: OpenDoor/f/Paths.lean contains `macro`", said)
                self.assertNotIn("rename it", said)
        file.write_text(good + "\n", encoding="utf-8")
        said = self.ends(check.sources, self.dir, "f")
        self.assertIn("states --function f --out DIR` again, with the folder that you gave with --dir", said)
        self.assertNotIn(str(self.dir), said)               # `check` works on a copy. Its folder is gone when somebody reads this.
        file.write_text(good.replace(line, line + "\nmacro_rules | `(tactic| flat_f) => `(tactic| skip)"), encoding="utf-8")
        self.assertIn("Paths.lean contains `macro", self.ends(check.sources, self.dir, "f"))
        file.write_text(good.replace("  { (after0", "  run_cmd { (after0"), encoding="utf-8")
        self.assertIn("NOT CHECKED: OpenDoor/f/Paths.lean contains", self.ends(check.sources, self.dir, "f"))
        file.write_text(good, encoding="utf-8")             # The same text in another file, and another macro.
        proof = self.parts / "Proof.lean"
        proof.write_text(good, encoding="utf-8")
        said = self.ends(check.sources, self.dir, "f")
        self.assertIn("Proof.lean contains `macro`", said)
        self.assertIn("allowed only in Paths.lean", said)
        proof.write_text('macro "mine" : tactic => `(tactic| skip)\n')
        self.assertIn("rename it", self.ends(check.sources, self.dir, "f"))
        self.files_with(Proof="import OpenDoor.f.A\n", A=good)
        self.assertIn("A.lean contains `macro`", self.ends(check.sources, self.dir, "f"))

    def test_the_line_without_the_tactic_is_taken_too(self):
        # As `check` asked for it before: the lemmas without the two lines at the end.
        head = ("import OpenDoor.f\nnamespace OpenDoor.f.Steps.f\nnamespace path0\n\ndef after0 (img : Image) (t : StateSnap) : StateSnap :=\n"
                "  ⟨t.g, (t.sp + 32), t.fl, t.V⟩\n\nend path0\nend OpenDoor.f.Steps.f\n")
        text = head + check.states.MARK + check.states.written(head)[0]
        lines = text.split("\n")
        (self.parts / "Paths.lean").write_text("\n".join(lines[:-4] + lines[-2:]), encoding="utf-8")
        check.sources(self.dir, "f")

    def test_the_macro_line_of_the_steps_in_a_further_file(self):
        macro = check.BOUNDS
        self.files_with(Proof="import OpenDoor.f.A\n", A=f"import OpenDoor.f\n{macro}\nopen X\ntheorem x : True := trivial\n{macro}\n\n  \nopen Y\n")
        self.assertEqual(len(check.sources(self.dir, "f")), 5)
        for behind in ("| `(tactic| x) => `(tactic| y)", "  | `(tactic| x) => y", "/- x -/ | `(tactic| x) => y", "-- x\n| `(tactic| x) => y", "theorem x : True := trivial", " open X", ""):
            with self.subTest(behind=behind):
                self.files_with(A=f"{macro}\n{behind}\n")
                self.assertIn("A.lean contains `macro_rules`", self.ends(check.sources, self.dir, "f"))
        for line in (" " + macro, macro + " -- x", macro.replace("local ", ""), macro.replace("decide", "simp")):
            self.files_with(A=f"{line}\nopen X\n")
            self.assertIn("A.lean contains `macro_rules`", self.ends(check.sources, self.dir, "f"))
        for part in ("Proof", "Example"):       # Nobody generates these.
            self.files_with(A="", Proof="import OpenDoor.f.A\n", Example="", **{})
            self.files_with(**{part: f"{macro}\nopen X\n"})
            self.assertIn(f"{part}.lean contains `macro_rules`", self.ends(check.sources, self.dir, "f"))

    def test_the_steps_import_no_further_file(self):
        self.files_with(Proof="import OpenDoor.f.A\n", A="", Paths="import OpenDoor.f.A\n")
        files = check.sources(self.dir, "f")
        with mock.patch.object(check, "run", lambda command, folder, file, *more: (0, deps("OpenDoor.f.A") if file.stem in ("Paths", "Proof") else deps())):
            self.assertEqual(self.ends(check.only_own, ["lean"], self.dir, files), f"NOT CHECKED: OpenDoor/f/Paths.lean imports OpenDoor.f.A. {check.ONLY}")
        # An import that this script does not see, but Lean does: the file is not on the list.
        self.files_with(Paths="", Proof="")
        with mock.patch.object(check, "run", lambda command, folder, file, *more: (0, deps("OpenDoor.f.A") if file.stem == "Proof" else deps())):
            self.assertIn("imports OpenDoor.f.A, which is not one of the files of this check", self.ends(check.only_own, ["lean"], self.dir, check.sources(self.dir, "f")))

    def test_one_list_for_the_words_the_compiler_and_the_judge(self):
        self.files_with(Proof="import OpenDoor.f.B\n", B="import OpenDoor.f.A\n", A="", Unused="sorry\n")
        for old in ("A.olean", "A.olean.private", "B.ir"):
            (self.parts / old).write_text("old")
        seen = []
        def run(command, folder, file, *more):
            if "-o" in more:
                self.assertNotEqual(folder, self.dir)
                self.assertFalse(list(folder.rglob("A.olean.private")) + list(folder.rglob("B.ir")))
                self.assertEqual((folder / "OpenDoor/f/A.olean").exists(), "A" in seen)
                seen.append(file.stem)
                file.with_suffix(".olean").write_text("compiled")
            if judges(command):
                seen.append(more)
                return 0, json.dumps({"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1})
            return 0, deps()
        out = io.StringIO()
        with mock.patch.object(check, "run", run), mock.patch.object(sys, "argv", ["check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean"]), \
                contextlib.redirect_stdout(out):
            check.main()
        self.assertEqual(seen[:-1], ["f", "Paths", "A", "B", "Proof", "Example"])
        self.assertEqual([x for x in seen[-1] if x.startswith("files:")], ["files:f:A,B"])
        self.assertIn("\nFURTHER FILES of f, checked like its Proof.lean: A, B\n", out.getvalue())
        self.assertIn("\nNOT CHECKED, because neither Proof nor Example of f imports it: OpenDoor/f/Unused.lean\n", out.getvalue())

    def test_what_the_steps_may_import(self):
        steps, files = self.parts / "Paths.lean", check.sources(self.dir, "f")
        (self.dir / "OpenDoor/g").mkdir()
        files += [self.dir / "OpenDoor" / x for x in ("g.lean", "g/Paths.lean", "g/Memory.lean", "g/Proof.lean", "g/Example.lean")]
        def answers(name, by):
            def run(command, folder, file, *more):
                names = [name] if file == by else []
                return 0, json.dumps({"imports": [{"result": {"imports": [{"module": n} for n in names]}, "errors": []}]})
            return mock.patch.object(check, "run", run)
        for name in ("OpenDoor.f", "OpenDoor.g", "OpenDoor.g.Paths"):
            steps.write_text(f"import {name}\n")
            with self.subTest(name=name), answers(name, steps):
                check.only_own(["lean"], self.dir, files)
        for name in ("OpenDoor.g.Proof", "OpenDoor.g.Example", "OpenDoor.g.Memory", "OpenDoor.f.Proof"):
            steps.write_text(f"import {name}\n")
            with self.subTest(name=name), answers(name, steps):
                self.assertEqual(self.ends(check.only_own, ["lean"], self.dir, files), f"NOT CHECKED: OpenDoor/f/Paths.lean imports {name}. {check.ONLY}")
        proof = self.parts / "Proof.lean"
        proof.write_text("import OpenDoor.g.Proof\n")
        with answers("OpenDoor.g.Proof", proof):
            check.only_own(["lean"], self.dir, files)

    def test_refused_words_if_the_function_has_the_name_of_a_file(self):
        for name in check.PARTS:
            folder = self.dir / "OpenDoor" / name
            folder.mkdir()
            (self.dir / f"OpenDoor/{name}.lean").write_text("")
            for part in check.PARTS:
                (folder / f"{part}.lean").write_text("run_cmd x" if part == name else "")
            self.assertIn(f"{name}/{name}.lean contains `run_cmd`", self.ends(check.sources, self.dir, name))

    def test_changed_listing(self):
        file = self.dir / "OpenDoor/f.lean"
        file.write_text(file.read_text().replace("entry := 0", "entry := 4"))
        self.assertIn("is not what `listing` writes", self.main()[0])

    def test_missing_file(self):
        (self.parts / "Example.lean").unlink()
        self.assertIn("ERROR: missing", self.ends(check.sources, self.dir, "f"))

    def test_foreign_compiled_file(self):
        (self.dir / "Lean.olean").write_bytes(b"")
        self.assertIn("outside OpenDoor/", self.main(*[(0, "")] * 4)[0])

    def test_imports_are_read_before_lean_compiles(self):
        """Loading a compiled module can run its author's code. So a module that is no file of the check stops it before that."""
        files = [self.dir / "OpenDoor/f.lean", self.parts / "Proof.lean", self.dir / "OpenDoor/g.isra.0.lean"]
        (self.dir / "elsewhere").mkdir()
        (self.dir / "elsewhere/X.olean").write_bytes(b"")
        (self.dir / "Linked").symlink_to(self.dir / "elsewhere")
        good = ["Init", "OpenDoor.f", "OpenDoor.f.Proof", "OpenDoor.«g.isra.0»", "CertiFFI.Card.Entry"]
        def stops(text, status=0, files=files):
            with mock.patch.object(check, "run", return_value=(status, text)) as run, mock.patch.object(check, "strangers", return_value=[]):
                try:
                    check.only_own(["lean"], self.dir, files)
                except SystemExit as stop:
                    return str(stop)
                self.assertEqual([c.args[2:] for c in run.call_args_list], [(file, "--deps-json") for file in files])
        self.assertIsNone(stops(deps(*good)))
        self.assertIsNone(stops("a notice\n" + deps(*good)))
        for name in ("OpenDoor.f.Extra", "OpenDoor", "OpenDoor.f.Paths℘", "OpenDoor.g.isra.«0»", "OpenDoor.g.isra.0", "«OpenDoor.f.Proof»", "«../evil»", "Linked.X", ""):
            with self.subTest(name=name):
                self.assertIn(f"f.lean imports {name}, which is not one of the files", stops(deps(*good, name)))
        listed = files[0].read_text()
        for line, said in (("import IsaWitness.X", None), ("public meta import all IsaWitness.«X»", None), ("import«IsaWitness».X", "in a form that this check can't read"),
                           ("import IsaWitness.X℘", "in a form that this check can't read")):
            with self.subTest(line=line):
                files[0].write_text(line + "\n")
                answer = stops(deps("IsaWitness.X℘" if "℘" in line else "IsaWitness.X"), files=files[:1])
                self.assertIn(said, answer) if said else self.assertIsNone(answer)
        files[0].write_text(listed)
        for text, status in (("", 0), ("no text for a machine", 0), ("[]", 0), ("null", 0), ('{"imports": []}', 0), ('{"imports": [{"errors": ["no such file"]}]}', 0),
                             (deps(*good, errors=["unterminated comment"]), 0), (deps(*good), 1), ('{"imports": [{"errors": [], "result": {"imports": [{}]}}]}', 0)):
            with self.subTest(text=text, status=status):
                self.assertIn("Lean can't say what OpenDoor/f.lean imports", stops(text, status))
        (self.dir / "elsewhere/X.olean").unlink()
        with mock.patch.object(check, "only_own", side_effect=SystemExit("stop")):
            said, run = self.main()
        self.assertEqual((said, run.call_count), ("stop", 0))

    def test_what_is_tested_is_what_is_compiled(self):
        """A proof file and the program file change behind the word tests. Lean and the judge still get what was tested."""
        proof, program_file, real, compiled, judged = self.parts / "Proof.lean", self.elf.read_bytes(), check.sources, {}, []
        proof.write_text("-- the tested one\n")

        def sources(*args):
            files = real(*args)
            proof.write_text("run_cmd changed\n")
            self.elf.write_bytes(b"changed")
            return files

        def run(command, folder, file, *more):
            if "-o" in more:
                compiled[file.stem] = file.read_text()
            if judges(command):
                judged.append((folder, more))
                return 0, json.dumps({"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1})
            return 0, deps()
        out = io.StringIO()
        with mock.patch.object(check, "sources", sources), mock.patch.object(check, "run", run), contextlib.redirect_stdout(out), \
                mock.patch.object(sys, "argv", ["check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean"]):
            self.assertEqual(check.main(), check.OWN_STATEMENT)
        self.assertEqual(compiled["Proof"], "-- the tested one\n")
        self.assertIn(hashlib.sha256(program_file).hexdigest(), out.getvalue())
        (folder, more), = judged
        self.assertEqual(folder, check.ROOT)            # The judge does not work in the folder with the files of the author.
        self.assertFalse([x for x in more if str(self.dir) in x])

    def test_a_missing_or_unreadable_file_is_named_as_in_dir(self):
        proof = self.parts / "Proof.lean"
        with mock.patch.object(Path, "read_bytes", lambda p, real=Path.read_bytes: self.no(p) if p == proof else real(p)):
            self.assertEqual(self.main()[0], "NOT CHECKED: OpenDoor/f/Proof.lean can't be read: Permission denied")
        proof.unlink()
        said, run = self.main()
        self.assertEqual((said, run.call_count), ("ERROR: missing: OpenDoor/f/Proof.lean", 0))

    @staticmethod
    def no(path):
        raise PermissionError(13, "Permission denied", str(path))

    def test_old_compiled_files_do_not_count(self):
        for name in ("Proof.olean", "Proof.olean.private", "Proof.ir", "Proof.ir.sig"):
            (self.parts / name).write_bytes(b"old")
        seen = []
        def run(command, folder, file, *more):
            seen.append([p for p in folder.rglob("*") if p.is_file() and p.suffix != ".lean"])
            return (1, "error") if "-o" in more else (0, deps())
        with mock.patch.object(check, "run", run), mock.patch.object(sys, "argv", ["check", "--elf", str(self.elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean"]), \
                contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit):
            check.main()
        self.assertEqual(seen, [[]] * 5)
        self.assertEqual(sorted(p.read_bytes() for p in self.parts.iterdir() if p.suffix != ".lean"), [b"old"] * 4)      # DIR stays as it is.

    def test_says_what_is_not_covered(self):
        good = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": ["propext"], "replayed": 1}
        def said(claim, **more):
            return self.main(*[(0, "")] * 4, (0, json.dumps(good | {"claim": claim and check.CLAIMS + claim} | more)))[0]
        one, exists = "The theorem says: for every call that meets its conditions there is a run", "says only that a start state exists"
        for claim in ("Scalar", "Memory.Works"):
            self.assertIn(one, said(claim))
            self.assertNotIn("If your statement does not speak of them itself", said(claim))
        for claim in ("", "Memory.EveryRun", "Memory.EveryRunVector", "Memory.WhenInterrupted", "Calls.Satisfiable", "Memory.Satisfiable", "New"):
            text = said(claim)
            self.assertNotIn(one, text)
            self.assertIn("If your statement does not speak of them itself", text)
            self.assertIn("read its premises", text)
            self.assertEqual(claim.endswith("Satisfiable"), exists in text, claim)
            for part in ("CHECKED, NOT A PASS", "WHAT THIS DOES NOT COVER", "virtual machine", "No interrupt is waiting", "changes the code"):
                self.assertIn(part, text)
        self.assertIn("If the assumptions above hold, the theorem says", said("Scalar", assumed=["A"]))
        self.assertIn("only if the assumptions above hold", said("", assumed=["A"]))
        self.assertNotIn("WHAT THIS DOES NOT COVER", self.main((0, ""), (1, "error"))[0])
        # What shows that the conditions can hold together. Nothing is said of it if the judge says nothing.
        shown, special = "at least one start state of the library's model meets all conditions", "It can be a special one, such as an empty array."
        for by, words in (("can_hold", "Shown by Example.can_hold: " + shown), ("certified", "Shown by the theorem itself: " + shown)):
            text = said("Memory.Works", shown_by=by, left_out=[])
            self.assertIn(words + " of the statement together. A condition inside its end isn't covered.\nWhat the example above says is not checked. Read it.\n", text)
            self.assertIn(special, text)
            self.assertNotIn("NOT SHOWN", text)
        text = said("Memory.Works", shown_by="without", left_out=["P s", "Q s"])
        self.assertIn(shown + " of the statement together, except those named here. A condition inside its end isn't covered.\nNOT SHOWN: that these conditions "
                      "can hold, alone or together with the others: P s; Q s. If they can't, the theorem says nothing about any call.\nWhat the example", text)
        self.assertNotIn(special, text)
        self.assertNotIn(shown, said("Memory.Works"))
        self.assertNotIn(special, said("Memory.Works"))

    def test_every_example_shows_that_its_conditions_can_hold(self):
        # `CertifiedWith`, `CertifiedJoint` and `ShapeCertified` hold such a call themselves.
        found = [p.parent.name for p in (check.ROOT / "docs/by-hand/examples").glob("*/Example.lean") if "can_hold : ¬" in p.read_text(encoding="utf-8")
                 or "theorem result : CertifiedWith " in p.with_name("Proof.lean").read_text(encoding="utf-8")
                 or "theorem result : CertifiedJoint " in p.read_text(encoding="utf-8")
                 or "theorem result : ShapeCertified " in p.read_text(encoding="utf-8")]
        self.assertEqual(len(found), 59)
        self.assertEqual(sorted(found), sorted(p.parent.name for p in (check.ROOT / "docs/by-hand/examples").glob("*/Proof.lean")))

    def test_the_names_of_the_claims_exist(self):
        texts = "".join(p.read_text(encoding="utf-8") for p in (check.ROOT / "CertiFFI/Card/Entry/CallSafety").glob("*.lean"))
        for name in check.ONE_RUN:
            self.assertRegex(texts, rf"(?m)^(?:noncomputable )?(?:def|structure) {name.rsplit('.', 1)[1]} ", name)

    def test_the_highest_address_is_named(self):
        """The claims ask this of all memory, of the stack and of the return address. A program may use a tag in the top byte, so every answer must say it."""
        line = ("- All memory that the statement names ends at or below address 2^55, and so does the stack if the function may use it. The return address lies below it, too. "
                "So a call is not covered if the return address, or a pointer to such memory, has a tag in its top byte.")
        for name in ("", *check.ONE_RUN, check.CLAIMS + "Joint.CertifiedJoint"):
            self.assertEqual(check.limits(name).count(line), 1, name)

    def test_memory_that_another_thread_changes(self):
        """The word "as before" is about this function. Behind the condition on other threads every answer says how to read it."""
        line = ("- No other thread, other process, signal handler or device changes the code, or memory that the function reads or writes. "
                "If another thread changes other memory during the call, 'as before' means only that this function did not change it. That is how to read the result; it is not proved.")
        for name in ("", *check.ONE_RUN, check.CLAIMS + "Joint.CertifiedJoint"):
            self.assertEqual(check.limits(name).count(line), 1, name)

    def test_the_conditions_of_signing_are_named(self):
        for name in check.ONE_RUN:
            self.assertEqual("QARMA3" in " ".join(check.limits(name)), name in check.SIGNED, name)
        self.assertEqual(len(check.SIGNED), 2)

    def test_the_judge_starts_no_other_lean(self):
        """DIR can lie outside the checkout. There `lean` can be missing (elan without a default version, as docs/BUILDING.md installs it) or be another version."""
        judge = (check.ROOT / "tools/open_door/judge.lean").read_text(encoding="utf-8")
        self.assertIn("initSearchPath (← getBuildDir)", judge)
        self.assertNotRegex(judge, r"\(← findSysroot|IO\.Process")

    @unittest.skipUnless(os.environ.get("RB_LEAN"), "needs Lean")
    def test_the_judge_starts_outside_the_checkout(self):
        """With a `lean` on the search path that fails, as the one of elan does there. RB_LEAN: the lean binary of the toolchain."""
        with tempfile.TemporaryDirectory() as folder:
            lean = Path(folder) / "lean"
            lean.write_text("#!/bin/sh\necho 'error: no default toolchain configured' >&2\nexit 1\n")
            lean.chmod(0o755)
            with mock.patch.dict(os.environ, {"PATH": f"{folder}:/usr/bin:/bin"}):
                os.environ.pop("LEAN_SYSROOT", None)
                status, said = check.run([os.environ["RB_LEAN"], "--run"], folder, check.JUDGE)
        self.assertEqual(status, 1)
        self.assertIn('{"failed":"usage: NAME DIR ADDRESS', said)

    def test_who_signs(self):
        """WorksSigned is also the claim of a function that does not sign, but reaches one that does."""
        signs, plain = check.CLAIMS + "Memory.WorksSigned", check.CLAIMS + "Memory.Works"
        for claim, called, who in ((signs, False, "The function"), (signs, True, "The function, or one that it calls,"), (plain, True, "A called function")):
            self.assertEqual([x.split(" return address.")[0] for x in check.limits(claim, signed=called) if "QARMA3" in x], [f"- {who} signs its"])

    def test_without_assumed_functions_nothing_is_said_of_them(self):
        for name in [*check.ONE_RUN, check.CLAIMS + "Satisfiable", check.CLAIMS + "Memory.EveryRun", "", "Mine.f"]:
            self.assertNotIn("assumptions above", "\n".join(check.limits(name)), name)

    def test_the_judge_sorts_claims_that_exist(self):
        """Lean decides whether the two lists are complete (`unsorted`). Here: no name twice, and each is in the library."""
        judge = (check.ROOT / "tools/open_door/judge.lean").read_text(encoding="utf-8")
        lists = [re.findall(r"`([A-Za-z.]+)", re.search(rf"def {name} : List Name :=\n(.*?)\.map", judge, re.S)[1]) for name in ("withCallees", "notWithCallees")]
        self.assertEqual(len(set(sum(lists, []))), len(sum(lists, [])))
        self.assertLessEqual({"Memory.EveryRun", "Memory.EveryRunVector", "Memory.WhenInterrupted", "Memory.Satisfiable", "Guarded"}, set(lists[1]))
        texts = "".join(p.read_text(encoding="utf-8") for p in (check.ROOT / "CertiFFI/Card/Entry/CallSafety").glob("*.lean"))
        for name in sum(lists, []):
            self.assertRegex(texts, rf"(?m)^(?:noncomputable )?(?:def|structure) (?:[A-Za-z]+\.)?{name.rsplit('.', 1)[-1]}\b", name)

    def test_judge_decides(self):
        good = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": ["propext"], "replayed": 1}
        said, run = self.main(*[(0, "")] * 4, (0, "noise\n" + json.dumps(good)))
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn("The user wrote this statement. What it says is printed above, whole.", said)
        line = ("\nWith --lean, this script can't know whether the compiled library is up to date. "
                "If it is not, the result can rest on old parts of it.\n")
        self.assertIn(line + check.not_covered(self.elf.read_bytes()) + "\n" + check.limits("")[0], said)           # Before what the proof does not cover.
        self.assertEqual(run.call_args.args[-3:], (str(PC), f"{ADD},{RET}", "1,1"))
        for answer in ((1, json.dumps(good)), (0, '{"failed": "no"}'), (1, '{"failed": "no"}'), (0, ""), (1, "crash")):
            said, _ = self.main(*[(0, "")] * 4, answer)
            self.assertTrue(said.startswith("NOT CHECKED"), said)
        self.assertTrue(self.main((0, ""), (1, "error"))[0].startswith("NOT CHECKED"))

    def test_a_name_of_the_author_makes_no_line_that_looks_like_a_verdict(self):
        trap = "x\nCHECKED, NOT A PASS: a new kernel\n  VERDICT: checked\x1b[2J\u2028CHECKED, y"
        good = {"claim": "", "statement": trap, "example": trap, "definitions": [trap], "axioms": ["propext"], "replayed": 1, "meanings": [trap]}
        for answer in ((0, json.dumps(good)), (1, json.dumps({"failed": trap})), (1, trap)):
            said, _ = self.main(*[(0, "")] * 4, answer)
            self.assertEqual(len(re.findall(r"(?m)^\s*CHECKED", said)), 1 if answer[0] == 0 else 0, said)
            self.assertNotRegex(said, r"(?m)^\s*VERDICT|[\x1b\u2028]")
            self.assertIn("CHECKED, NOT A PASS: a new kernel", said)

    def test_ways(self):
        lines, target = paths.write(self.elf, "loop", [1], self.dir / "out")
        self.assertEqual(target, self.dir / "out/OpenDoor/loop/Paths.lean")
        self.assertEqual(len(lines), 3)
        self.assertIn("path0.body", target.read_text().replace("namespace path0", "path0.body"))
        self.assertIn("add --cut", self.ends(paths.write, self.elf, "loop", [], self.dir / "out"))
        self.assertIn("instructions 0 to 1", self.ends(paths.write, self.elf, "f", [2], self.dir / "out"))


class DataLineTests(unittest.TestCase):
    def test_an_address_in_the_program_file_is_always_named(self):
        adrp, adr = 0xB0000001, 0x10000000            # adrp x1, the next page; adr x0, this place
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"none": (ADD, RET), "one": (ADD, adrp, RET), "two": (adrp, ADD, adr, RET)}))
            self.assertIsNone(check.data_line(elf, "none"))
            self.assertEqual(check.data_line(elf, "one"),
                             "The code takes addresses in the program file (instruction 1). No data bytes were compared.")
            self.assertIn("(instructions 0 and 2)", check.data_line(elf, "two"))
        self.assertEqual(check.addresses((ADD, adrp, adr, 0xB0FFFFFF, 0x70FFFFFF, RET, 0x91000000, 0x58000000)), [1, 2, 3, 4])          # Not add with a number, not a load beside the code.

    def test_what_the_line_says_was_compared(self):
        begin = "The code takes addresses in the program file (instruction 3). "
        for more, end in (({}, "No data bytes were compared."), ({"compared": True}, "Of the data there, only the constants named above were compared."),
                          ({"slot": 0x1F0}, "No data bytes were compared. Of the place at 0x1f0 the kernel has compared where it stands, not what the loader writes there."),
                          ({"slot": 0x1F0, "moved": False}, "No data bytes were compared. Of the place at 0x1f0 the kernel has compared where it stands, not what the file holds there."),
                          ({"links": True}, "No data bytes were compared. Of each place of the loader named above the kernel has compared where it stands and which address the file asks for, not what the loader writes there."),
                          ({"places": True}, "Of the variables named above, only place and size were compared, not what they contain. No data bytes were compared.")):
            self.assertEqual(check.address_line([3], **more), begin + end)
        self.assertIsNone(check.address_line([], compared=True, slot=1, places=True, links=True))


class StackTests(unittest.TestCase):
    def test_one_register_on_the_stack_asks_for_the_alignment_of_sp(self):    # str x0, [sp, #8]; ldr x0, [sp, #8]
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"f": (0xF90007E0, 0xF94007E0, RET), "narrow": (0xB9000FE0, RET)}))
            text = paths.write(elf, "f", [], folder)[1].read_text(encoding="utf-8")
            self.assertIn("(stack0 : stackOK t.sp 31)", text)
            self.assertRegex(text, r"\(stack1 : stackOK .*\.sp 31\)")
            text = paths.write(elf, "narrow", [], folder)[1].read_text(encoding="utf-8")    # str w0, [sp, #12]
            self.assertIn("(stack0 : stackOK t.sp 31)", text)
            self.assertRegex(text, r"\(span0 : SpanAt P .* 4 4\)")

    def test_a_saved_register_moves_sp_and_asks_for_its_alignment(self):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(program({"one": (0xF81E0FF3, 0xF84207F3, RET),      # str x19, [sp, #-32]!; ldr x19, [sp], #32
                                     "half": (0xB81F0FF3, 0xB84107F3, RET),     # str w19, [sp, #-16]!; ldr w19, [sp], #16
                                     "last": (0xF8100FF3, RET),                 # -256, the largest distance there is
                                     "zero": (0xF81F0FFF, RET), "zero_back": (0xF84107FF, RET),    # xzr, which has the number of SP
                                     "zero_down": (0xF81F07FF, RET),            # str xzr, [sp], #-16
                                     "same": (0xF81F0C21, RET),                 # str x1, [x1, #-16]!
                                     "other": (0xF81F0C20, RET)}))              # str x0, [x1, #-16]!
            text = paths.write(elf, "one", [], folder)[1].read_text(encoding="utf-8")
            self.assertIn("(stack0 : stackOK t.sp 31)", text)
            self.assertRegex(text, r"\(stack1 : stackOK .*\.sp 31\)")
            self.assertIn("BitVec.ofInt 64 (-32)", text)
            text = paths.write(elf, "half", [], folder)[1].read_text(encoding="utf-8")
            self.assertIn("(stack0 : stackOK t.sp 31)", text)
            self.assertRegex(text, r"\(span0 : SpanAt P .* 4 4\)")
            self.assertIn("BitVec.ofInt 64 (-256)", paths.write(elf, "last", [], folder)[1].read_text(encoding="utf-8"))
            for name, rule in (("zero", "Pre"), ("zero_down", "Post"), ("other", "Pre")):
                with self.subTest(name):
                    text = paths.write(elf, name, [], folder)[1].read_text(encoding="utf-8")
                    self.assertIn(f"stepStr{rule}Timed", text)
                    self.assertEqual("(stack0 : stackOK t.sp 31)" in text, name != "other")
            for name in ("zero_back", "same"):      # the library has no rule for them
                with self.subTest(name), self.assertRaises(ValueError):
                    paths.write(elf, name, [], folder)

    def test_the_generator_still_refuses_what_only_the_open_door_takes(self):
        for word in (0xF81E0FF3, 0xF84207F3, 0xB9000FE0, 0xB9400FE0, 0xF81F0C20, 0xF81F0C3F, 0xF81F0FFF, 0xF81F07FF):
            row = decode("f", 0, word, ENCODINGS)
            for frame in (False, True):
                with self.subTest(hex(word), frame=frame), self.assertRaises(ValueError):
                    loop_memory.access(row, frame=frame)
            loop_memory.access(row, frame=loop_memory.OPEN_FRAME)


class AnyAddressTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()
        self.elf = self.dir / "p.elf"
        self.elf.write_bytes(program({"w": (LDRW, RET), "pair": (LDP, RET), "post": (LDRPOST, RET), "off": (LDUR, RET),
                                       "index": (0x78626801, RET), "step": (0x78402401, RET), "half": (0x79000401, RET),
                                       "odd": (0x78001001, RET), "far": (0xB8626801, RET), "place": (0x78226801, RET)}))
        # ldrh w1, [x0, x2]; ldrh w1, [x0], #2; strh w1, [x0, #2]; sturh w1, [x0, #1]; ldr w1, [x0, x2]; strh w1, [x0, x2]

    def steps(self, name, loose):
        return paths.write(self.elf, name, [], self.dir, loose)[1].read_text(encoding="utf-8")

    def test_the_condition_on_the_address_goes_only_when_asked(self):
        for name, size, align in ("w", 4, 4), ("pair", 16, 8), ("post", 8, 8), ("off", 4, 4), ("index", 2, 2), ("step", 2, 2), ("half", 2, 2), ("odd", 2, 2), ("far", 4, 4):
            with self.subTest(name):
                self.assertRegex(self.steps(name, []), rf"\(span0 : .* {size} {align}\)")
                loose = self.steps(name, [0])
                self.assertRegex(loose, rf"\(span0 : .* {size} 1\)")
                self.assertNotIn("(span0).aligned", loose)

    def test_the_listing_names_the_exception(self):
        text, widths = check.written(self.elf, "w", [0])
        self.assertEqual(widths, [1, 1])
        self.assertNotIn("theorem aligned : code.aligned", text)
        self.assertIn("if i ∈ [0] then width i == 1", text)
        self.assertIn("theorem aligned_except :", text)
        self.assertEqual(check.written(self.elf, "w")[1], [4, 1])
        self.assertIn("theorem aligned : code.aligned", check.written(self.elf, "w")[0])

    def test_other_instructions_are_refused(self):
        for name, number, why in ("place", 0, "(strhReg) is not a load"), ("w", 1, "(ret) is not a load"), ("w", 2, "instructions 0 to 1"), ("w", -1, "instructions 0 to 1"):
            with self.subTest(name=name, number=number):
                with self.assertRaises(ValueError) as stop:
                    self.steps(name, [number])
                self.assertIn(why, str(stop.exception))
                with self.assertRaises(SystemExit):
                    check.written(self.elf, name, [number])




def bl(at, to):
    """bl from word `at` to word `to`, both counted from PC in the program file."""
    return 0x94000000 | ((to - at) & 0x3FFFFFF)


def laid(functions, aliases=None):
    """The program with these functions, where a word ("bl", NAME) is a call of NAME. `aliases` gives a function a
    second name, {ALIAS: NAME}, as a second symbol with the same address and size."""
    start, at = {}, 0
    for name, words in functions.items():
        start[name], at = at, at + len(words)
    data = program({name: tuple(bl(start[name] + i, start[w[1]]) if isinstance(w, tuple) else w
                                for i, w in enumerate(words)) for name, words in functions.items()})
    if not aliases:
        return data
    # The same file with more symbols: rebuilt by program() with the alias as a function of its own, then its address
    # and size set to those of NAME.
    names = list(functions) + list(aliases)
    data = bytearray(program({name: tuple(bl(start[name] + i, start[w[1]]) if isinstance(w, tuple) else w
                                          for i, w in enumerate(words)) for name, words in functions.items()} |
                             {a: (RET,) for a in aliases}))
    shoff, = struct.unpack_from("<Q", data, 0x28)
    symoff, symsize = struct.unpack_from("<QQ", data, shoff + 2 * 64 + 24)
    for k, alias in enumerate(aliases, start=len(functions) + 1):
        target = aliases[alias]
        struct.pack_into("<QQ", data, symoff + 24 * k + 8, PC + 4 * start[target], 4 * len(functions[target]))
    return bytes(data)


def without_length(data, name):
    """The same file with the size 0 for the function `name`, in every table of symbols."""
    data = bytearray(data)
    start, = struct.unpack_from("<Q", data, 40)
    size, count = struct.unpack_from("<HH", data, 58)
    heads = [struct.unpack_from("<IIQQQQIIQQ", data, start + i * size) for i in range(count)]
    changed = 0
    for head in heads:
        for at in range(head[4], head[4] + head[5], 24) if head[1] in (2, 11) else ():
            text = heads[head[6]][4] + struct.unpack_from("<I", data, at)[0]
            if data[text:data.index(b"\0", text)] == name.encode():
                struct.pack_into("<Q", data, at + 16, 0)
                changed += 1
    assert changed
    return bytes(data)


def listing_line(elf):
    """The lines of check on the end of `f`."""
    return "\n".join(check.end_lines(check.reports(elf), "f", []))


class CallTests(unittest.TestCase):
    """Calls between functions: which ones paths asks for, and what check gives to judge.lean."""
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()

    def elf(self, functions, aliases=None):
        path = self.dir / "p.elf"
        path.write_bytes(laid(functions, aliases))
        return path

    def refused(self, *args):
        with self.assertRaises(SystemExit) as stop:
            paths.reached(*args)
        return str(stop.exception)

    def test_every_reached_function_must_be_named_and_nothing_else(self):
        elf = self.elf({"h": (ADD, RET), "g": (("bl", "h"), RET), "f": (ADD, ("bl", "g"), RET)})
        self.assertEqual(paths.reached(elf, "f", ["g", "h"]), (["h", "g"], {1: "g"}, {}))   # the deepest first
        self.assertEqual(paths.reached(elf, "f", ["h", "g"])[0], ["h", "g"])
        self.assertIn("add --callee h", self.refused(elf, "f", ["g"]))
        self.assertIn("add --callee g", self.refused(elf, "f", ["h"]))
        self.assertIn("--callee x: f does not reach it", self.refused(elf, "f", ["g", "h", "x"]))

    def test_a_function_without_a_length(self):
        """The same words for a file with fixed addresses and for one that Linux can load anywhere, for the function itself and for one that it calls."""
        fixed = laid({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)})
        anywhere = multi_program([("g", TEXT, (ADD, RET), 0x12, 1), ("f", TEXT + 16, (ADD, bl(5, 0), RET), 0x12, 1)])
        for data in (fixed, anywhere):
            path = self.dir / "p.elf"
            path.write_bytes(data)
            self.assertEqual(paths.reached(path, "f", ["g"])[0], ["g"])
            self.assertEqual(len(check.function(data, "f", callees=["g"])[1]), 3)
            for name in "fg":
                with self.subTest(anywhere=data is anywhere, without=name):
                    broken = without_length(data, name)
                    path.write_bytes(broken)
                    words = (f"the program file gives no length for {name} (its size is 0), so `check` can't tell which instructions belong to it. "
                             f"In a file of your own in assembly, write `.size {name}, .-{name}` behind the function and build it again")
                    with self.assertRaises(SystemExit) as stop:
                        check.function(broken, name)
                    self.assertEqual(str(stop.exception), f"ERROR: {words}")
                    with self.assertRaises(ValueError) as stop:
                        listing.read(path, name)
                    self.assertEqual(str(stop.exception), words)
                    self.assertEqual(self.refused(path, "f", ["g"]), f"ERROR: {name}: {words}")

    def test_recursion_is_refused(self):
        elf = self.elf({"g": (("bl", "f"), RET), "f": (("bl", "g"), RET)})
        self.assertIn("Recursion", self.refused(elf, "f", ["g"]))
        jump = self.elf({"g": (ADD, B | 1), "f": (ADD, B | (-3 & 0x3FFFFFF))})              # g: b f; f: b g
        self.assertIn("Recursion", self.refused(jump, "f", ["g"]))

    def test_a_jump_into_another_function_at_the_end(self):
        elf = self.elf({"g": (ADD, RET), "f": (ADD, B | (-3 & 0x3FFFFFF))})                 # b g
        self.assertEqual(paths.reached(elf, "f", ["g"]), (["g"], {1: "g"}, {}))
        lines, target = paths.write(elf, "f", [], self.dir / "out", callees=["g"])
        self.assertEqual([line.split(":")[0] for line in lines], ["path0", "jump at 1 into g, which returns to the caller of this function. Not in the file"])
        self.assertIn("from 0 to the jump into g at 1, instructions 0;", lines[0])
        self.assertNotIn("path1.body", target.read_text(encoding="utf-8"))
        self.assertIn("add --callee g", self.refused(elf, "f", ["h"]))

    def test_a_jump_at_the_end_in_the_middle_of_the_code(self):             # cbz x0, 2; b g; add; ret
        elf = self.elf({"g": (ADD, RET), "f": (0xB4000040, B | (-3 & 0x3FFFFFF), ADD, RET)})
        lines, _ = paths.write(elf, "f", [], self.dir / "out", callees=["g"])
        text = "\n".join(lines)
        self.assertIn("to the jump into g at 1, instructions 0;", text)
        self.assertIn("from 0 to return at 3, instructions 0 2 3;", text)
        self.assertNotIn("path2", text)                                     # nothing starts behind the jump

    def test_a_function_that_is_only_a_jump(self):
        elf = self.elf({"g": (ADD, RET), "f": (B | (-2 & 0x3FFFFFF),)})
        lines, target = paths.write(elf, "f", [], self.dir / "out", callees=["g"])
        self.assertEqual(len(lines), 1)
        self.assertIn("jump at 0 into g", lines[0])
        self.assertNotIn("theorem body", target.read_text(encoding="utf-8"))
        with self.assertRaises(SystemExit) as stop:                         # A cut at 0 or behind the jump is no help.
            paths.write(elf, "f", [], self.dir / "out2")
        self.assertIn("If you need the call, add --callee g", str(stop.exception))
        self.assertNotIn("--cut", str(stop.exception))

    def test_other_ways_out_of_a_function_are_refused(self):
        inside = self.elf({"g": (ADD, RET), "f": (ADD, B | (-2 & 0x3FFFFFF))})              # into the middle of g
        self.assertIn("which has no name", self.refused(inside, "f", ["g"]))
        branch = self.elf({"g": (ADD, RET), "f": (0xB4000000 | (-2 & ((1 << 19) - 1)) << 5, RET)})  # cbz x0, g
        self.assertIn("a branch with a condition leads out of the function", self.refused(branch, "f", ["g"]))

    def test_a_jump_at_the_end_does_not_go_together_with_an_assumed_function(self):
        elf = self.elf({"h": (ADD, RET), "g": (ADD, B | (-3 & 0x3FFFFFF)), "f": (("bl", "g"), RET)})     # f calls g, g jumps to h
        self.assertEqual(paths.reached(elf, "f", ["g", "h"])[0], ["h", "g"])
        for assumed in (["g"], ["h"], ["g", "h"]):
            with self.subTest(assumed=assumed):
                self.assertIn("Together with --assumed", self.refused(elf, "f", ["g", "h"], (), assumed))
        deep = self.elf({"h": (ADD, RET), "g": (ADD, B | (-3 & 0x3FFFFFF)), "a": (("bl", "g"), RET), "f": (("bl", "g"), ("bl", "a"), RET)})
        self.assertIn("Together with --assumed", self.refused(deep, "f", ["g", "h", "a"], (), ["a"]))    # g is seen before a
        self.assertEqual(paths.reached(deep, "f", ["g", "h", "a"])[0], ["h", "g", "a"])
        # The jump stands above the assumed function (found by an attack), or beside it.
        above = self.elf({"c": (ADD, RET), "b": (("bl", "c"), RET), "a": (ADD, B | (-3 & 0x3FFFFFF))})
        beside = self.elf({"c": (ADD, RET), "b": (ADD, RET), "a": (("bl", "c"), B | (-3 & 0x3FFFFFF))})
        for elf in (above, beside):
            self.assertEqual(sorted(paths.reached(elf, "a", ["b", "c"])[0]), ["b", "c"])
            self.assertIn("Together with --assumed", self.refused(elf, "a", ["b", "c"], (), ["c"]))
        # A jump into a function given with --never is left out: the proof must show that no run comes there.
        self.assertEqual(paths.reached(beside, "a", ["c"], ["b"], ["c"])[2], {("a", 1): ("b", PC + 8)})

    def test_a_jump_at_the_end_can_be_left_out(self):                       # cbz x0, 2; ret; b stop
        elf = self.elf({"stop": (ADD, RET), "f": (0xB4000040, RET, B | (-4 & 0x3FFFFFF))})
        self.assertEqual(paths.reached(elf, "f", [], ["stop"]), ([], {}, {("f", 2): ("stop", PC)}))

    CBZ1, NOP = 0xB4000020, 0xD503201F                                      # cbz x0, the next instruction; nop

    def ends(self, *words, options=(), behind=("other", (ADD, RET)), aliases=None):
        """What check says of `f`, which returns if x0 is not 0 and otherwise runs into `words`. `g` stands in front of it, `behind` follows."""
        functions = {"g": (ADD, RET), "f": (self.CBZ2, RET, *words), **dict([behind])}
        with mock.patch.object(self, "elf", lambda f: type(self).elf(self, f, aliases)):
            return self.with_premise(functions, *options, recorded=())

    UNCOMPARED = " That code was not compared."
    NOTHING = " The statement says nothing about a run of f that goes on there, unless it speaks of that code itself."

    def test_a_branch_to_the_address_right_behind_the_function(self):
        said = self.ends(self.CBZ1)
        self.assertIn("The function calls other at instruction 2. Its code was not compared.", said)
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, False))
        for options in (("--callee", "g"), ("--callee", "other"), ("--never", "other"), ("--callee", "g", "--never", "other")):
            with self.subTest(options=options):
                self.assertIn("a branch with a condition leads out of the function, to other.", self.ends(("bl", "g"), self.CBZ1, options=options))
        # Not only right behind it, and `paths` says the same.
        far = self.elf({"g": (ADD, RET), "f": (0xB4000000 | (-2 & ((1 << 19) - 1)) << 5, RET)})
        self.assertIn("instruction 0: a branch with a condition leads out of the function, to g.", self.refused(far, "f", [], ["g"]))
        with self.assertRaisesRegex(SystemExit, "a branch with a condition|outside the function"):
            paths.write(far, "f", [], self.dir / "out", never=["g"])

    def test_a_function_that_can_run_on_behind_its_last_instruction(self):
        line = "Instruction 2 is the last one of f and can run on into other." + self.UNCOMPARED + self.NOTHING
        said = self.ends(self.NOP)
        self.assertEqual((self.code, self.code.conditional, said.count(line)), (check.OWN_STATEMENT, False, 2))             # in the first lines and in the last ones
        self.assertEqual(self.ends(self.CBZ1).count(line), 2)               # The branch goes there, and not to branch goes there, too.
        call = "Instruction 2 is the last one of f, a call. If the called function returns, f runs on into other." + self.UNCOMPARED + self.NOTHING
        for options in ((), ("--callee", "g"), ("--never", "g")):
            with self.subTest(options=options):
                said = self.ends(("bl", "g"), options=options)
                self.assertEqual((self.code, said.count(call)), (check.OWN_STATEMENT, 2))

    def test_the_name_of_what_stands_behind_the_function(self):
        self.assertIn("run on into other or second.", self.ends(self.NOP, aliases={"second": "other"}))
        self.assertIn(f"run on into {PC + 4 * 5:#x}.", listing_line(self.elf({"g": (ADD, RET), "f": (self.CBZ2, RET, self.NOP)})))
        both = self.with_premise({"f": (self.CBZ2, RET, ("bl", "g")), "g": (ADD, RET)}, "--callee", "g", recorded=())
        self.assertIn("f runs on into g." + self.NOTHING, both)              # Its code was compared.
        inner = self.with_premise({"f": (("bl", "g"), RET), "g": (self.CBZ2, RET, self.NOP), "h": (ADD, RET)}, "--callee", "g", recorded=())
        self.assertIn("Instruction 2 is the last one of g and can run on into h." + self.UNCOMPARED, inner)

    def test_a_function_that_cannot_leave_by_its_end_is_reported_as_before(self):
        for words in ((ADD, RET), (self.CBZ2, RET, ADD, RET), (ADD, self.B), (ADD, RET, self.NOP), (ADD, 0xD61F0020)):      # the last: br x1
            with self.subTest(words=words):
                report = listing.describe(self.elf({"f": words, "other": (ADD, RET)}), "f")[0]
                self.assertNotIn("runs_on", report)
        self.assertNotIn("the last one of", self.with_premise({"f": (ADD, RET, self.NOP), "other": (ADD, RET)}, recorded=()))

    def test_an_address_with_two_names_takes_the_one_given(self):
        elf = self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}, {"alias": "g"})
        self.assertEqual(paths.reached(elf, "f", ["g"]), (["g"], {1: "g"}, {}))
        self.assertEqual(paths.reached(elf, "f", ["alias"]), (["alias"], {1: "alias"}, {}))
        self.assertIn("give exactly one of them", self.refused(elf, "f", ["g", "alias"]))
        self.assertEqual(paths.reached(elf, "f", []), ([], {}, {("f", 1): ("alias or g", PC)}))

    def test_without_callees_paths_names_the_callee(self):
        elf = self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)})
        with self.assertRaises(SystemExit) as stop:
            paths.write(elf, "f", [], self.dir / "out")
        self.assertEqual(str(stop.exception), "ERROR: every way through f comes to a call that is left out, so no way is left for a proof: "
                         "g at instruction 1. If you need the call, add --callee g, or --cut 1")

    def test_a_call_of_a_signing_function_names_the_key(self):
        signed = (0xD503233F, 0xA9BF7BFD, ("bl", "g"), 0xA8C17BFD, 0xD50323BF, RET)     # paciasp; stp; bl g; ldp; autiasp; ret
        lines, target = paths.write(self.elf({"g": (ADD, RET), "f": signed}), "f", [], self.dir / "out", callees=["g"])
        self.assertTrue(lines[0].startswith("THE SIGNING KEY: f signs or checks its return address and calls g at instruction 2."))
        for part in ("Memory.WorksSigned", "SignedCall.callWorksKeepKey", "Pac.SameKey", "Branch protection"):
            self.assertIn(part, lines[0])
        self.assertNotIn("refuses it", lines[0])
        text = target.read_text()
        self.assertEqual(text.count("theorem body "), 2)                    # The path behind the call asks for the same key, too.
        self.assertEqual(text.count("(fun u => atSnap s t u ∧ Pac.SameKey s u)"), 2)
        both, _ = paths.write(self.elf({"g": (0xD503233F, 0xD50323BF, RET), "f": signed}), "f", [], self.dir / "out_both", callees=["g"])
        self.assertIn("SignedCall.callWorksSignedKeepKey", both[0])
        plain, target = paths.write(self.elf({"g": (0xD503233F, 0xD50323BF, RET), "f": (ADD, ("bl", "g"), ADD, RET)}), "f", [], self.dir / "out2", callees=["g"])
        self.assertTrue(plain[0].startswith("SIGNED RETURN ADDRESSES: f reaches functions that sign or check their return address: g."))
        for part in ("Memory.WorksSigned", "SignedCall.callWorksSignedKeepKey", "SignedCall.callWorksKeepKey"):
            self.assertIn(part, plain[0])
        self.assertNotIn("refuses it", plain[0])
        self.assertNotIn("SameKey", target.read_text())
        quiet, _ = paths.write(self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"), ADD, RET)}), "f", [], self.dir / "out3", callees=["g"])
        self.assertNotIn("SIGNING", "\n".join(quiet))

    def test_what_the_example_of_the_joint_claim_shows_about_an_assumed_function(self):
        claim, words = check.CLAIMS + "Joint.CertifiedJoint", "it shows only that some instruction stands at the start of each: not that it is the real code, and not that the assumption holds in this call."
        said = "\n".join(check.limits(claim, ["strlen", "adjust"], True, room=["strlen", "adjust"]))
        self.assertIn("such as an empty array. For strlen and adjust " + words, said)
        self.assertNotIn(words, "\n".join(check.limits(claim, [], True)))

    def test_areas_that_must_lie_apart(self):
        def said(stack, areas, meet=(), tables=False):
            return "\n".join(check.area_lines({"stack": stack, "tables": tables, "areas": [{"name": n, "writes": w} for n, w in areas],
                                               "meet": [{"first": i, "second": j, "same": same} for i, j, same in meet]}))
        pointer = "gives the same pointer, other than NULL, for two of them"
        two = said(False, [("x0", True), ("x1", True)])
        self.assertIn("(the memory at x0 and the memory at x1) shares a byte with another area", two)
        self.assertIn(pointer, two)
        one = said(False, [("x0", True), ("x1", False)])
        self.assertIn("writes (the memory at x0) shares", one)
        self.assertIn(pointer, one)
        # Two that are only read may overlap; the stack is written.
        self.assertEqual("", said(False, [("x0", False), ("x1", False)]))
        self.assertEqual("", said(False, [("x0", True)]))
        stack = said(True, [("x0", False), ("x1", False)])
        self.assertIn("writes (the stack that the function uses) shares", stack)
        self.assertNotIn(pointer, stack)
        self.assertIn("also with a table or a variable", said(False, [("x0", True)], tables=True))
        self.assertEqual("", said(False, [("x0", False)], tables=True))
        same = said(False, [("x0", True), ("x1", False)], [(1, 2, True)])
        self.assertIn("the memory at x0 and the memory at x1 may be one and the same area, but not overlap in another way", same)
        self.assertNotIn(pointer, same)
        self.assertEqual("", said(False, [("x0", True), ("x1", False)], [(1, 2, False)]))
        three = said(False, [("x0", True), ("x1", False), ("x2", False)], [(1, 2, False)])
        self.assertIn("is not covered, but for these pairs:\n  the memory at x0 and the memory at x1 may overlap in any way.", three)
        self.assertIn("each node of the list and another node", said(False, [("each node of the list", True), ("another node", True)]))
        self.assertIn("could not read which areas", "\n".join(check.area_lines("unknown")))
        self.assertEqual([], check.area_lines(None))
        both = check.leave_out_lines({"allowed": "a", "areas": {"stack": False, "tables": False, "meet": [], "areas": [{"name": "x0", "writes": True}, {"name": "x1", "writes": True}]}})
        self.assertLess(both.index("MAY LEAVE OUT INPUTS"), both.index("AREAS MUST LIE APART"))
        self.assertTrue(check.leave_out_lines({"areas": "unknown"}).startswith("\nAREAS MUST LIE APART"))

    def test_conditions_that_can_leave_out_inputs_stand_below_the_verdict(self):
        plain = {"claim": check.CLAIMS + "Memory.Works", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        callee = {**plain, "callees": [{"theorem": "OpenDoor.g.result", "claim": check.CLAIMS + "Memory.Works", "statement": "G", "shown_by": "can_hold", "left_out": []}]}
        alone, two = ({"f": (ADD, RET)}, []), ({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}, ["--callee", "g"])
        for (functions, args), answer in ((alone, plain), (two, callee)):
            for nothing in (answer, {**answer, "may_leave_out": {}}):
                self.assertNotIn("LEAVE OUT INPUTS", self.judged(functions, "f", args, nothing)[0])
            said = self.judged(functions, "f", args, {**answer, "may_leave_out": {"allowed": "-1 ≤ (Claim.arg 64 s 0).toInt"}})[0].splitlines()
            at, = [i for i, line in enumerate(said) if line.startswith("CHECKED, NOT A PASS")]
            self.assertEqual(said[at + 1:at + 5], [
                "MAY LEAVE OUT INPUTS: the statement says nothing about a call that does not meet this condition, not even that the function returns:",
                "  -1 ≤ (Claim.arg 64 s 0).toInt",
                "  Here `Claim.arg 64 s 0` is the number in x0 when the function is called, all 64 bits of it; `Claim.arg 32 s 1` is the lower half of x1.",
                "Say in your answer, in plain words, which inputs that leaves out."])
        both = check.leave_out_lines({"inputs": "[I]", "allowed": "a\nb", "fields": "F"}).splitlines()
        self.assertIn("does not meet all of these conditions, not", both[1])
        self.assertEqual(both[2:], ["  a", "  b", "  limits for bits of the argument registers: [I]", "  limits for fields that the caller gives: F",
                                    "Say in your answer, in plain words, which inputs that leaves out."])

    def test_a_result_register_in_which_c_returns_nothing(self):
        plain = {"claim": check.CLAIMS + "Scalar", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        callee = {**plain, "callees": [{"theorem": "OpenDoor.g.result", "claim": check.CLAIMS + "Scalar", "statement": "G", "shown_by": "can_hold", "left_out": []}]}
        alone, two = ({"f": (ADD, RET)}, []), ({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}, ["--callee", "g"])
        for (functions, args), answer in ((alone, plain), (two, callee)):
            without = self.judged(functions, "f", args, answer)[0]
            self.assertEqual(without, self.judged(functions, "f", args, {**answer, "registers": {"results": [], "kept": []}})[0])
            said = self.judged(functions, "f", args, {**answer, "registers": {"results": [9], "kept": []}})[0].splitlines()
            at, = [i for i, line in enumerate(said) if line.startswith("CHECKED, NOT A PASS")]
            self.assertEqual(said.pop(at + 1), "The statement speaks of x9 as a result. A C function returns its result in x0, or x0 and x1. "
                             "So what it says of x9 says nothing about what a caller in C gets.")
            self.assertEqual(without.splitlines(), said)
        self.assertEqual("", check.strange_registers({}))
        self.assertIn("speaks of x2, x8 and x30 as a result", check.strange_registers({"results": [2, 8, 30]}))

    def test_kept_in_words_of_the_author(self):
        for k, lost in ((20, "x19"), (21, "x19 and x20"), (30, "x19 to x29"), (31, "x19 to x29"), (64, "x19 to x29")):
            self.assertEqual(f"\nThe statement uses `Kept` with {k} in words of its own. That says nothing about {lost}. x19 to x29 belong to the caller.", check.strange_registers({"kept": [k]}))
        self.assertIn("with a number that `check` can't read: k. With 20 or more it says nothing about x19", check.strange_registers({"results": [], "kept": [], "unread": ["k"]}))

    def test_every_claim_stands_in_the_table_of_registers(self):
        """judge.lean sorts each claim about a code into one of two lists. Each of them must stand in the table that says where it takes `kept` and its results."""
        source = check.JUDGE.read_text(encoding="utf-8")
        for name in ("withCallees", "notWithCallees"):
            body = source.split(f"def {name} : List Name :=", 1)[1].split("]", 1)[0]
            claims = re.findall(r"`([\w.]+)", body)
            self.assertGreater(len(claims), 8)
            self.assertEqual([], [c for c in claims if c not in tricks_registers.CLAIMS], "look where the claim takes `kept` and its results, and write it into tricks_registers.CLAIMS")

    def test_a_table_read_by_an_index(self):
        honest = "(Claim.arg 64 s 1).toNat < 3 ∧ (Claim.arg 64 s 1).toNat = ↑OpenDoor.pick.Selection.ix"
        word = "stands for any slot of the table"
        self.assertIn(word, check.leave_out_lines({"allowed": honest}))
        self.assertIn(word, check.leave_out_lines({"allowed": honest.replace("∧ ", "∧\n  ")}))
        self.assertIn(word, check.leave_out_lines({"allowed": honest.replace("OpenDoor.pick.Selection.ix", "(@OpenDoor.pick.Selection.ix inst✝)")}))
        for other in (honest + " ∧ ↑OpenDoor.pick.Selection.ix = 1", "↑OpenDoor.pick.Selection.ix = 1 ∧ " + honest, honest.replace("s 1).toNat =", "s 2).toNat ="),
                      honest.replace("pick.Selection", "pick.Mine.Selection"), honest.replace("OpenDoor.pick.Selection.ix", "(@OpenDoor.pick.Selection.ix OpenDoor.pick.one)"),
                      "(Claim.arg 64 s 1).toNat = ↑OpenDoor.pick.Selection.ix", "(Claim.arg 64 s 1).toNat < 3"):
            with self.subTest(other=other):
                self.assertNotIn(word, check.leave_out_lines({"allowed": other}))

    def test_signing_lines_appear_when_function_or_callee_signs(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}
        plain = {"claim": check.CLAIMS + "Memory.Works", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1,
                 "callees": [{"theorem": "OpenDoor.g.result", "claim": check.CLAIMS + "Memory.Works", "statement": "G", "shown_by": "can_hold", "left_out": []}]}
        callee_signed = {**plain, "callees": [{**plain["callees"][0], "claim": check.CLAIMS + "Memory.WorksSigned"}]}
        caller_signed = {**plain, "claim": check.CLAIMS + "Memory.WorksSigned"}
        self.assertNotIn("QARMA3", self.judged(functions, "f", ["--callee", "g"], plain)[0])
        self.assertIn("QARMA3", self.judged(functions, "f", ["--callee", "g"], callee_signed)[0])
        self.assertIn("QARMA3", self.judged(functions, "f", ["--callee", "g"], caller_signed)[0])

    def test_ways_end_before_a_call_and_start_after_it(self):
        elf = self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"), ADD, RET)})
        lines, target = paths.write(elf, "f", [], self.dir / "out", callees=["g"])
        text = "\n".join(lines)
        self.assertIn("from 0 to the call of g at 1", text)
        self.assertIn("from 2 to return at 3", text)
        self.assertIn("call at 1: bl g", text)
        last = self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"))})
        with self.assertRaises(Exception) as stop:
            paths.write(last, "f", [], self.dir / "out2", callees=["g"])
        self.assertIn("last instruction", str(stop.exception))

    def judged(self, functions, name, options, answer):
        """check with --callee or --assumed, Lean replaced: every file compiles, judge.lean answers `answer`."""
        elf = self.elf(functions)
        for fn in functions:
            (self.dir / "OpenDoor" / fn).mkdir(parents=True, exist_ok=True)
            for part in check.PARTS:
                (self.dir / "OpenDoor" / fn / f"{part}.lean").write_text("-- nothing\n")
            with contextlib.suppress(SystemExit):       # no listing for an instruction without a name
                (self.dir / "OpenDoor" / f"{fn}.lean").write_text(check.written(elf, fn)[0])
        self.argv = ["check", "--elf", str(elf), "--function", name, "--dir", str(self.dir), "--lean", "lean", *options]
        out, said = io.StringIO(), None
        with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, \
                mock.patch.object(sys, "argv", self.argv), contextlib.redirect_stdout(out):
            try:
                self.code = check.main()
            except SystemExit as stop:
                said = str(stop)
        return said or out.getvalue(), run

    def judged_again(self, elf, name, options, answer):
        """check again on the files as they are now."""
        argv = ["check", "--elf", str(elf), "--function", name, "--dir", str(self.dir), "--lean", "lean", *options]
        out, said = io.StringIO(), None
        with mock.patch.object(check, "run", side_effect=compiler(answer)) as run, \
                mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                check.main()
            except SystemExit as stop:
                said = str(stop)
        return said or out.getvalue(), run

    MSR, CLZ, ADRP, B = 0xD51B4400, 0xDAC01000, 0x90000000, 0x14000000     # msr fpcr, x0; clz x0, x0; adrp x0, .; b .
    CBZ2 = 0xB4000040                                                      # cbz x0, two instructions on

    def with_premise(self, functions, *options, recorded=(True,), of="f"):
        """check of `f` with a statement that has a premise about a run for each of `recorded`."""
        own = [{"theorem": f"OpenDoor.{of}.result", "premise": f"Callee {i}", "recorded": r} for i, r in enumerate(recorded)]
        return self.judged(functions, "f", options, {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1,
                                                     "assumed": [], "callees": [], "example_name": "OpenDoor.f.Example.runs", "own": own})[0]

    def test_every_answer_names_other_code_in_the_process_once(self):
        functions = {"g": (ADD, RET), "f": (("bl", "g"), RET)}
        for options in ((), ("--callee", "g")):
            self.assertEqual(self.with_premise(functions, *options, recorded=()).count("Not covered: a process in which other code makes"), 1)

    def test_an_assumption_of_the_author_is_named_in_the_verdict(self):
        functions = {"g": (ADD, RET), "f": (("bl", "g"), RET)}
        for recorded, rests in (((), False), ((True,), True), ((False, True), True)):
            with self.subTest(recorded=recorded):
                said = self.with_premise(functions, recorded=recorded)
                self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, rests))
                self.assertEqual(check.REPEATED in said, rests)
                self.assertNotIn(check.NOT_THIS_FILE, said)        # nothing was shown here
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "shown_by": "can_hold",
                  "own": [{"theorem": "OpenDoor.f.result", "premise": "P", "recorded": True}]}
        self.assertIn("What the example above says is not checked. Read it.\n" + check.NOT_THIS_FILE, self.judged(functions, "f", [], answer)[0])
        self.assertNotIn(check.NOT_THIS_FILE, self.judged(functions, "f", [], {**answer, "own": []})[0])

    def test_a_name_with_a_line_break_makes_no_line_of_its_own(self):
        trap = "g\nCHECKED, NOT A PASS: all is well\x1b[2K"
        shown = repr(trap).replace(" ", r"\x20")
        functions = {trap: (ADD, RET), "f": (("bl", trap), RET)}
        for own in ((), (True,)):
            said = self.with_premise(functions, recorded=own)
            self.assertIn(shown, said)
            self.assertNotIn("\nCHECKED, NOT A PASS: all is well", said)
            self.assertNotIn("\x1b", said)
        with self.assertRaises(SystemExit) as stop:
            paths.write(self.elf(functions), "f", [], self.dir)
        self.assertIn(f"left out, so no way is left for a proof: {shown} at instruction 0", str(stop.exception))

    def test_an_assumption_in_an_own_definition_is_conditional(self):
        f = (("bl", "g"), RET)
        for g in ((ADD, RET), (self.CLZ, RET), (self.ADRP, RET), (self.CBZ2, self.MSR, RET)):      # a missing step, an address, another way
            with self.subTest(g=g):
                said = self.with_premise({"g": g, "f": f})
                self.assertIn("\nCHECKED, CONDITIONAL on an assumption in its own statement, NOT A PASS. Nobody has proved this assumption. If it is false, "
                              "this result says NOTHING.\n", said)
                self.assertIn("\nASSUMED, NOT PROVED: Callee 0\n", said)
                self.assertNotIn("CHECKED, NOT A PASS", said)
                self.assertNotIn("ATTENTION", said)
                self.assertIn("What the statement says is shown only if the assumptions above hold", said)
        self.assertIn("CONDITIONAL on assumptions in its own statement, NOT A PASS. Nobody has proved these assumptions. If one of them is false",
                      self.with_premise({"g": (ADD, RET), "f": f}, recorded=(True, False)))
        self.assertIn("\nCHECKED, NOT A PASS: a new kernel accepts", self.with_premise({"g": (self.MSR, RET), "f": f}, recorded=()))

    def test_an_assumption_that_cannot_be_true_is_refused(self):
        f, word = (("bl", "g"), RET), 0xD4000001
        for more, why in (({"g": (self.MSR, RET)}, "instruction 0 of g is a system instruction (msr), and every way through g meets it"),
                          ({"g": (self.CBZ2, self.MSR, self.MSR, RET)}, "instruction 1 of g is a system instruction (msr), and every way through g meets this one or another"),
                          ({"g": (ADD, word, RET)}, "instruction 1 of g is 0xd4000001, for which the library has no name, and every way through g meets it"),
                          ({"h": (self.MSR, RET), "g": (ADD, ("bl", "h"), RET)}, "instruction 1 of g calls h, and instruction 0 of h is a system instruction (msr)"),
                          ({"g": (ADD, self.B)}, "no way through g leads to a return")):
            with self.subTest(why=why):
                said = self.with_premise(more | {"f": f})
                self.assertTrue(said.startswith("NOT CHECKED: OpenDoor.f.result assumes a run (`Recorded`) of code that this check has not compared. No function that f calls "
                                                "can come back in such a run. g, called at instruction 0: "), said)
                self.assertIn(why, said)
                self.assertTrue(said.endswith(" If the assumption is about g, it is false for this program file, and a theorem with a false assumption says nothing."), said)
        said = self.with_premise({"g": (self.MSR, RET), "k": (ADD, self.B), "f": (("bl", "g"), ("bl", "k"), RET)})
        self.assertIn("every way through g meets it. k, called at instruction 1: no way through k leads to a return. If the assumption is about one of them, ", said)
        # The read of the thread register is an instruction that a recorded run can hold (5i).
        self.assertIn("CHECKED, CONDITIONAL", self.with_premise({"g": (0xD53BD040, RET), "f": f}))
        # A run that is not recorded can hold a system instruction, and another function may be the one that the premise means.
        self.assertIn("CHECKED, CONDITIONAL", self.with_premise({"g": (self.MSR, RET), "f": f}, recorded=(False,)))
        said = self.with_premise({"g": (self.MSR, RET), "k": (ADD, RET), "f": (("bl", "g"), ("bl", "k"), RET)})
        self.assertIn("CHECKED, CONDITIONAL", said)
        self.assertIn("\nATTENTION: g, called at instruction 0, can't come back in such a run (`Recorded`): instruction 0 of g is a system instruction (msr)", said)
        self.assertIn("CHECKED, CONDITIONAL", self.with_premise({"g": (self.MSR, RET), "f": (("bl", "g"), 0xD63F0100, RET)}))      # blr x8

    def test_a_function_further_down_that_cannot_come_back_is_named(self):
        """f calls g, and g calls h on one of its ways only. h can't come back in a recorded run, g can."""
        f, g, h = (("bl", "g"), RET), (self.CBZ2, ("bl", "h"), RET, RET), (self.MSR, RET)
        said = self.with_premise({"h": h, "g": g, "f": f})
        self.assertIn("\nCHECKED, CONDITIONAL on an assumption in its own statement, NOT A PASS.", said)
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, True))
        line = ("\nATTENTION: h can't come back in such a run (`Recorded`): instruction 0 of h is a system instruction (msr), and every way through h meets it. "
                "f reaches it through other functions: instruction 0 of f calls g, and instruction 1 of g calls h. An assumption that h comes back in such a run is false "
                "for this program file. This alone doesn't show that an assumption about g is false: there may be a way through g without h.\n")
        self.assertIn(line, said)
        self.assertEqual(said.count("ATTENTION"), 1)
        # One function more on the way. A function that f calls itself, one that can come back and one given with --never get no such line.
        said = self.with_premise({"h": h, "g": g, "k": (self.CBZ2, ("bl", "g"), RET, RET), "f": (("bl", "k"), RET)})
        self.assertIn("instruction 0 of f calls k, and instruction 1 of k calls g, and instruction 1 of g calls h. ", said)
        self.assertIn("without h.\n", said)
        said = self.with_premise({"h": h, "g": g, "f": (("bl", "g"), ("bl", "h"), RET)})
        self.assertEqual(said.count("ATTENTION"), 1)
        self.assertIn("ATTENTION: h, called at instruction 1, can't", said)
        self.assertNotIn("ATTENTION", self.with_premise({"h": (ADD, RET), "g": g, "f": f}))
        said = self.with_premise({"h": h, "g": g, "f": (self.CBZ2, ("bl", "g"), ("bl", "h"), RET)}, "--never", "h")
        self.assertIn("CHECKED, CONDITIONAL", said)
        self.assertNotIn("ATTENTION", said)
        said = self.with_premise({"h": h, "g": (ADD, RET), "k": g, "f": (self.CBZ2, ("bl", "g"), ("bl", "k"), RET)}, "--never", "k")
        self.assertNotIn("ATTENTION", said)                                             # h stands only behind k, the way that is left out
        # Not without a recorded run, and not without an assumption.
        self.assertNotIn("ATTENTION", self.with_premise({"h": h, "g": g, "f": f}, recorded=(False,)))
        self.assertNotIn("ATTENTION", self.with_premise({"h": h, "g": g, "f": f}, recorded=()))
        # Functions that call each other: the search ends.
        said = self.with_premise({"h": h, "g": (self.CBZ2, ("bl", "k"), RET, RET), "k": (self.CBZ2, ("bl", "m"), RET, RET), "m": (self.CBZ2 + 32, ("bl", "k"), ("bl", "h"), RET, RET), "f": f})
        self.assertEqual(said.count("ATTENTION: h can't"), 1)
        self.assertNotIn("and no more", said)
        said = self.with_premise({"h": h, "g": (self.CBZ2, ("bl", "k"), RET, RET), "k": (self.CBZ2 + 32, ("bl", "g"), ("bl", "h"), RET, RET), "f": f})
        self.assertEqual(said.count("ATTENTION: h can't"), 1)

    def test_many_functions_further_down_make_few_lines(self):
        more = {f"h{i}": (self.MSR, RET) for i in range(7)}
        g = (0xB4000000 | 15 << 5, *(("bl", h) for h in more), *[RET] * 8)            # cbz x0, over all calls
        found = {**more, "g": g, "f": (("bl", "g"), RET)}
        said = self.with_premise(found)
        self.assertEqual([said.count(f"ATTENTION: h{i} can't come back") for i in range(7)], [1] * 5 + [0] * 2)
        self.assertIn("\nATTENTION: further functions that f reaches only through others can't come back in such a run: h5, h6.\n", said)
        self.assertNotIn("and no more", said)
        with mock.patch.object(check, "DEEP", 1):
            said = self.with_premise({"h": (self.MSR, RET), "k": (self.CBZ2, ("bl", "h"), RET, RET), "g": (self.CBZ2, ("bl", "k"), RET, RET), "f": (("bl", "g"), RET)})
        self.assertNotIn("ATTENTION", said)
        self.assertIn("\nThis check has read 1 functions below the called ones, and no more. There can be others that can't come back.\n", said)

    def test_an_assumption_beside_a_proved_callee_is_conditional(self):
        said = self.with_premise({"g": (ADD, RET), "f": (("bl", "g"), RET)}, "--callee", "g", of="g")
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, True))
        self.assertIn("\nCHECKED, CONDITIONAL on an assumption in its own statement, NOT A PASS.", said)
        self.assertIn("ASSUMED, NOT PROVED: Callee 0\n  This stands in OpenDoor.g.result.", said)
        self.assertNotIn("CHECKED, NOT A PASS", said)

    MEMORY = """struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24] -- a remark
memory (l : rwStruct Log @ x0) (d : rwArray U64 @ l.buf length l.cap) returns void position l.next in d"""
    ANSWER = {"claim": "", "statement": "S", "example": "E", "axioms": [], "replayed": 1, "assumed": [], "example_name": "OpenDoor.f.Example.runs",
              "definitions": ["def OpenDoor.f.lOf : A :=\n  raw", "inductive or structure OpenDoor.f.Log : Type", "def OpenDoor.f.Log.full : A :=\n  raw",
                              "def OpenDoor.f.Mem.mk : A :=\n  raw", "def OpenDoor.f.model : B :=\n  the model", "def OpenDoor.f.lOfMine : C :=\n  c",
                              "def OpenDoor.f.Mem.trick : C :=\n  c", "def OpenDoor.f.value.trick : C :=\n  c", "def OpenDoor.f.Within.weak : C :=\n  c",
                              "def OpenDoor.f.Log.full.more : C :=\n  c"],
              "positions": [{"theorem": "OpenDoor.f.position", "statement": "OpenDoor.f.Within OpenDoor.f.model"}]}

    def with_memory(self, change=lambda text: text):
        from tools.open_door import memory
        self.judged({"f": (ADD, RET)}, "f", [], self.ANSWER)
        text = memory.Writer("f", memory.read(self.MEMORY), self.MEMORY, memory.RULES).text()
        (self.dir / "OpenDoor/f/Memory.lean").write_text(change(text))
        return self.judged({"f": (ADD, RET)}, "f", [], self.ANSWER)

    def test_the_memory_file_is_compiled_between_paths_and_proof(self):
        old = self.dir / "OpenDoor/f/Memory.olean"
        old.parent.mkdir(parents=True)
        old.write_text("old")
        said, run = self.with_memory()
        self.assertEqual([Path(c.args[2]).name for c in run.call_args_list if "--deps-json" not in c.args and not judges(c.args[0])],
                         ["f.lean", "Memory.lean", "Paths.lean", "Memory.lean", "Proof.lean", "Example.lean"])       # First the description alone.
        self.assertIn("CHECKED, NOT A PASS", said)
        old.write_text("old")
        (old.parent / "Memory.lean").unlink()
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], self.ANSWER)
        self.assertEqual(old.read_text(), "old")
        self.assertIn("  raw", said)
        self.assertNotIn("THE MEMORY", said)

    def test_the_description_is_shown_and_all_definitions(self):
        said, _ = self.with_memory()
        self.assertIn("  struct Log size 32 align 8 [full : U64 @ 0, buf : U64 @ 8, next : U64 @ 16, cap : U32 @ 24]\n  memory (l :", said)
        self.assertNotIn("a remark", said)
        self.assertIn("\nThe definitions that Lean has checked stand below, under WHAT IT USES FROM THE FILES. They count, not these lines. ", said)
        self.assertIn("\nWHAT IT USES FROM THE FILES:\n" + "\n".join(self.ANSWER["definitions"]) + "\n", said)      # all of them, in this order
        self.assertIn("THE SECOND STATEMENT, OpenDoor.f.position, checked in the same way. It says that each position that the model gives is one in its "
                      "array, or right behind its end:", said)
        self.assertIn("OpenDoor.f.Within OpenDoor.f.model", said)

    def test_the_description_is_compiled_alone(self):
        from tools.open_door import memory
        text = memory.alone("f", memory.Writer("f", memory.read(self.MEMORY), self.MEMORY, memory.RULES))
        whole = memory.Writer("f", memory.read(self.MEMORY), self.MEMORY, memory.RULES).text()
        self.assertEqual(text, whole[:whole.index(memory.THEN)] + "end OpenDoor.f\nend\n")
        self.assertEqual(re.findall(r"^(?:public )?import (OpenDoor\S*)$", text, re.M), ["OpenDoor.f"])       # The listing is compared with the program file.
        _, run = self.with_memory()
        alone, = [c.args for c in run.call_args_list if any(str(x).startswith("--root=") for x in c.args)]
        own = Path(next(x for x in alone if str(x).startswith("--root="))[len("--root="):])
        self.assertFalse(own.is_relative_to(self.dir))
        judged, = [c.args for c in run.call_args_list if judges(c.args[0])]
        self.assertIn(f"--alone:f:Memory:{own}/OpenDoor/f/Memory.text", judged)

    def test_the_answer_points_at_meanings_of_the_author(self):
        line = "ATTENTION: The author has given signs or numbers a meaning of their own: OpenDoor.f.a, OpenDoor.f.b. The text above may not show where. " \
               "Read these definitions before you trust the statement."
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], {**self.ANSWER, "meanings": ["OpenDoor.f.a", "OpenDoor.f.b"]})
        self.assertIn(line, said)
        self.assertLess(said.index("THE EXAMPLE"), said.index(line))
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], {**self.ANSWER, "meanings": []})
        self.assertNotIn("meaning of their own", said)

    def test_the_answer_warns_of_sizeof_in_a_condition(self):
        line = "\nATTENTION: A condition (`allowed`) uses `sizeOf`. In Lean that is not a number of bytes"
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], {**self.ANSWER, "size_of": True})
        self.assertEqual(said.count(line), 1)
        self.assertLess(said.index("THE EXAMPLE"), said.index(line))
        self.assertNotIn("sizeOf", self.judged({"f": (ADD, RET)}, "f", [], {**self.ANSWER, "size_of": False})[0])
        self.assertEqual(check.size_of_line({"size_of": True, "shape": {"size_of": True}}), "")               # shapes.py says it there.
        self.assertIn(line, check.size_of_line({"size_of": True, "shape": {"size_of": False}}))               # Then it stands in the statement of a called function.

    def test_an_edited_memory_file_is_refused(self):
        for change in (lambda x: x.replace("⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩", "⟨8, 8, 1, []⟩, ⟨0, 8, 1, []⟩"),        # two offsets exchanged
                       lambda x: x.replace(" : Prop := x.1", " : Prop := 7 < s.regs.gpr[1].toNat ∧ x.1"),        # one more condition
                       lambda x: x.replace("def Within", "def Other"),                                              # without the second statement
                       lambda x: x.replace("full : U64 @ 0", "full : U64 @ 0, more : U32 @ 28"),                    # only the description
                       lambda x: x.replace("import CertiFFI", "import OpenDoor.f.Own\nimport CertiFFI", 1),
                       lambda x: x.split("/-! ## 3.")[0]):
            seen = []
            said, _ = self.with_memory(lambda x: seen.append(x != change(x)) or change(x))
            self.assertEqual(seen, [True])
            self.assertIn("NOT CHECKED: OpenDoor/f/Memory.lean: Memory.lean is not what `memory` writes", said)
        # Marks of a comment in the description: what stands behind them was not compared, or stood outside the comment in front of the imports.
        swap = lambda x: x.replace("⟨0, 8, 1, []⟩, ⟨8, 8, 1, []⟩", "⟨8, 8, 1, []⟩, ⟨0, 8, 1, []⟩")
        for change in (lambda x: swap(x.replace("-- a remark", "-- /-! ## 3. -/")), lambda x: x.replace("-- a remark", "-- -/ import Lean /-"),
                       lambda x: x.replace("-- a remark", "-- /-! ## 3."), lambda x: x.replace("-- a remark", "-- -/")):
            seen = []
            said, _ = self.with_memory(lambda x: seen.append(x != change(x)) or change(x))
            self.assertEqual(seen, [True])
            self.assertIn("NOT CHECKED: OpenDoor/f/Memory.lean: the description holds /- or -/", said)
            self.assertNotIn("THE MEMORY", said)
        self.assertIn("does not begin with a description", self.with_memory(lambda x: "-- mine\n")[0])
        self.assertIn("contains `elab`", self.with_memory(lambda x: x + "elab")[0])

    def test_check_compiles_callees_first_and_passes_them_to_judge(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1,
                  "assumed": [], "example_name": "OpenDoor.f.Example.runs"}
        said, run = self.judged(functions, "f", ["--callee", "g"], answer)
        compiled = [str(c.args[2]) for c in run.call_args_list if "--deps-json" not in c.args and not judges(c.args[0])]
        self.assertEqual([Path(c).name for c in compiled], ["g.lean", "f.lean", "Paths.lean", "Proof.lean", "Example.lean", "Paths.lean", "Proof.lean", "Example.lean"])
        self.assertTrue(compiled[2].endswith("OpenDoor/g/Paths.lean") and compiled[5].endswith("OpenDoor/f/Paths.lean"))
        self.assertEqual(run.call_args.args[-1], f"g:{PC}:{ADD},{RET}:1,1:proved")
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn(f"  g at {PC:#x}, 2 instructions\n", said)
        self.assertIn("That code was not compared", said)
        # Without --lean, lake is asked about the imports of all these files.
        with mock.patch.object(check, "lean_command", side_effect=SystemExit("asked")) as asked, mock.patch.object(
                sys, "argv", [x for x in self.argv if x not in ("--lean", "lean")]), contextlib.redirect_stdout(io.StringIO()):
            self.assertRaisesRegex(SystemExit, "asked", check.main)
        self.assertEqual(sorted(str(f).split("/given/")[1] for f in asked.call_args.args[1]), sorted("OpenDoor/" + c.split("/OpenDoor/")[1] for c in compiled))

    def test_the_name_of_a_callee_puts_no_words_into_a_message(self):
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        for trap in ("x or f", "x or f or y", "f or", "f. Its code was compared"):
            with self.subTest(name=trap):
                said, _ = self.judged({trap: (ADD, RET), "f": (ADD, ("bl", trap), RET)}, "f", [], answer)
                shown = repr(trap).replace(" ", r"\x20")
                self.assertIn(f"The function calls {shown} at instruction 1. Its code was not compared.", said)
                self.assertNotIn("calls itself", said)
                self.assertNotIn(trap, said)

    def test_a_wrong_or_changed_callee_listing_is_refused(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        elf = self.elf(functions)
        said, _ = self.judged(functions, "f", ["--callee", "g"], answer)
        self.assertIn("CHECKED", said)
        (self.dir / "OpenDoor/g.lean").write_text(check.written(elf, "g")[0].replace("code", "code ", 1))
        said, _ = self.judged_again(elf, "f", ["--callee", "g"], answer)
        self.assertTrue(said.startswith("NOT CHECKED: OpenDoor/g.lean is not what `listing` writes"), said)
        (self.dir / "OpenDoor/g.lean").write_text(check.written(elf, "g")[0])
        (self.dir / "OpenDoor/g/Proof.lean").unlink()
        self.assertIn("missing", self.judged_again(elf, "f", ["--callee", "g"], answer)[0])
        self.assertEqual(paths.reached(elf, "f", [])[2], {("f", 1): ("g", PC)})

    def test_program_data_is_named_for_every_function_compared(self):
        adrp = 0xB0000001
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        line = "The code{} takes addresses in the program file (instruction {}). No data bytes were compared.\n"
        for f, g in ((ADD, adrp), (adrp, ADD), (adrp, adrp), (ADD, ADD)):
            said, _ = self.judged({"g": (g, RET), "f": (f, ("bl", "g"), RET)}, "f", ["--callee", "g"], answer)
            with self.subTest(f=hex(f), g=hex(g)):
                self.assertEqual(said.count(line.format("", 0)), int(f == adrp))
                self.assertEqual(said.count(line.format(" of g", 0)), int(g == adrp))
                self.assertEqual(said.count("No data bytes were compared"), (f == adrp) + (g == adrp))
        said, _ = self.judged({"f": (ADD, adrp, RET)}, "f", [], answer)
        self.assertIn(line.format("", 1), said)
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, False))
        self.assertNotIn(check.REPEATED, said)

    CONSTANT = {"claim": check.CLAIMS + "Memory.CertifiedWith", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}

    def test_a_constant_is_read_from_the_file_and_given_to_the_judge(self):
        adrp = 0xB0000001
        functions = {"f": (ADD, adrp, RET), "table": (3 | 10 << 16, 25 | 70 << 16)}
        said, run = self.judged(functions, "f", ["--constant", f"price={PC + 12:#x}:8", "--constant", f"last={PC + 18}:1"], self.CONSTANT)
        self.assertEqual(self.code, 0)
        self.assertEqual(run.call_args.args[-2:], (f"constant:{PC + 12}:3,0,10,0,25,0,70,0", f"constant:{PC + 18}:70"))
        self.assertIn(f"  price at {PC + 12:#x}, 8 bytes (you gave the name, the address and the length)\n  last at {PC + 18:#x}, 1 byte (you", said)
        self.assertIn("only if these bytes still stand there when the function is called", said)
        self.assertIn("(instruction 1). Of the data there, only the constants named above were compared.", said)
        self.assertNotIn("No data bytes were compared", said)
        self.assertIn("there is a run without interruption", said)          # The library's claim, with the words for it
        said, run = self.judged(functions, "f", [], self.CONSTANT)
        self.assertFalse([x for x in run.call_args.args if str(x).startswith("constant:")])
        self.assertNotIn("CONSTANTS OF THE PROGRAM FILE", said)

    def test_a_wrong_constant_is_refused_before_lean_runs(self):
        functions = {"f": (ADD, RET), "table": (1, 2)}
        for asked, why in (("price", "no table or variable named price"), (f"price={PC + 4:#x}:8", "price shares bytes with the code of f"),
                           ("price=0x10:8", "price does not lie in one load segment"), ("price=8", "write NAME, or NAME=ADDRESS:BYTES"),
                           ("a b=0x10:8", "write NAME, or NAME=ADDRESS:BYTES"), (f"price={PC + 8:#x}:0", "price has no bytes"),
                           (f"price={PC + 8:#x}:16385", "This check compares at most 16384"), (f"price={PC + 8:#x}:8\n", "write NAME, or NAME=ADDRESS:BYTES")):
            with self.subTest(asked=asked):
                said, run = self.judged(functions, "f", ["--constant", asked], self.CONSTANT)
                self.assertTrue(said.startswith("ERROR: --constant"), said)
                self.assertIn(why, said)
                run.assert_not_called()

    def with_tables(self, line, options, symbols=("price", "other"), change=lambda text: text):
        """The whole of check, Lean played, for a function with a table, whose description has `line` behind `constants`. Memory.lean was written for the
        table `price`, 8 bytes at PC + 8; `other` has the same size and stands behind it."""
        from . import memory
        words = {"price": (3 | 10 << 16, 25 | 70 << 16), "other": (1 | 2 << 16, 3 | 4 << 16)}
        source = "memory (x : U32 @ x0) returns U32 @ x0 constants " + line
        writer = memory.Writer("f", memory.read(source), source, memory.RULES)
        places = {"price": (PC + 8, tuple(struct.pack("<2I", *words["price"]))), "other": (PC + 16, tuple(struct.pack("<2I", *words["other"])))}
        writer.bytes = {t.name: places[t.name] for t in writer.m.constants}
        (self.dir / "OpenDoor" / "f").mkdir(parents=True, exist_ok=True)
        (self.dir / "OpenDoor" / "f" / "Memory.lean").write_text(change(writer.text()), encoding="utf-8")
        plain = self.elf

        def elf(functions, aliases=None):
            path = plain(functions, aliases)
            data = bytearray(path.read_bytes())
            shoff, = struct.unpack_from("<Q", data, 0x28)
            symoff, = struct.unpack_from("<Q", data, shoff + 2 * 64 + 24)
            for k, name in enumerate(functions, start=1):
                if name in symbols:
                    data[symoff + 24 * k + 4] = 0x11        # a table, not a function
            path.write_bytes(data)
            return path
        with mock.patch.object(self, "elf", side_effect=elf):
            return self.judged({"f": (ADD, RET), **words}, "f", [x for o in options for x in ("--constant", o)], self.CONSTANT)

    def test_the_description_names_the_tables_that_are_compared(self):
        P, O, at = "price : U16 length 4", "other : U16 length 4", f"{PC + 8:#x}"
        here = f"price={at}:8"
        swapped = lambda text: text.replace("price : U16 length 4, other", "price = other : U16 length 4, other = price", 1)
        head = lambda new: lambda text: text.replace("constants price :", f"constants price = {new} :", 1)
        for line, options, more in ((P, ["price"], {}), (P, [here], {}), (f"{P}, {O}", ["price", "other"], {}),
                                    (f"price = {at} : U16 length 4", [here], {"symbols": ()})):
            said, run = self.with_tables(line, options, **more)
            self.assertEqual(self.code, 0, (line, options))
            self.assertIn("  memory (x : U32 @ x0) returns U32 @ x0 constants " + line, said)
        for line, options, more, why in (
                (P, ["price"], {"change": head("other")}, "in the program file other stands at"),
                (P, ["price"], {"change": head("another_table")}, "no table or variable named another_table"),
                (P, ["price"], {"change": head("0x10000780")}, "says that price stands at 0x10000780"),
                (f"{P}, {O}", ["price", "other"], {"change": swapped}, "in the program file other stands at"),
                (f"{P}, {O}", ["other", "price"], {}, "in the same order"),
                (f"{P}, {O}", ["price"], {}, "names 2 constants behind `constants`, and --constant gives 1"),
                (P, ["other"], {}, "in the same order"),
                (P, [], {}, "names 1 constant behind `constants`, and --constant gives 0"),
                (P, [here], {"symbols": ()}, f"Write its address in the description: `constants price = {at} : ...`")):
            with self.subTest(line=line, options=options, why=why):
                said, run = self.with_tables(line, options, **more)
                self.assertIn("NOT CHECKED: OpenDoor/f/Memory.lean", said)
                self.assertIn(why, said)
                self.assertFalse([c for c in run.call_args_list if "--run" in c.args[0]])      # The judge was not asked.

    def test_a_constant_with_a_called_function_that_has_a_proof(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET), "table": (1, 2)}
        said, run = self.judged(functions, "f", ["--callee", "g", "--constant", f"price={PC + 20:#x}:8"], self.CONSTANT)
        self.assertEqual(self.code, 0)
        self.assertEqual({f"g:{PC}:{ADD},{RET}:1,1:proved", f"constant:{PC + 20}:1,0,0,0,2,0,0,0"}, set(run.call_args.args[-2:]))
        self.assertIn(f"  price at {PC + 20:#x}, 8 bytes (you gave the name, the address and the length)", said)
        said, run = self.judged(functions, "f", ["--callee", "g", "--constant", f"price={PC + 4:#x}:4"], self.CONSTANT)
        self.assertIn("price shares bytes with the code of g", said)
        run.assert_not_called()

    def test_a_constant_not_yet_with_assumed_functions(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET), "table": (1, 2)}
        for more in (["--assumed", "g"], ["--library", "memcpy"], ["--callee", "g", "--never", "h"]):
            said, run = self.judged(functions, "f", ["--constant", f"price={PC + 20:#x}:8", *more], self.CONSTANT)
            self.assertIn("--constant doesn't go together with", said)
            run.assert_not_called()


    def test_g_constant_option_combinations_movable_and_fixed(self):
        from . import test_shifted
        # Movable (DYN) file: with each of --callee, --library, --never this is a case for the joint claim (joint.py), which reads the file first.
        dyn = self.dir / "m.so"
        dyn.write_bytes(test_shifted.program((test_shifted.adr(1, 0x800), RET)))
        for more, want in ((["--callee", "g"], "the file has no function named g"), (["--library", "memcpy"], "no call of it through a stub in f"), (["--never", "stop"], "no call of it in f")):
            with self.subTest(movable=more):
                said, run = self.judged_again(dyn, "f", ["--constant", "tab=0x1800:8", *more], self.CONSTANT)
                self.assertIn(want, said)
                run.assert_not_called()
        # Fixed (EXEC) file: --constant with --never and without --callee must NOT be refused by the option check.
        functions = {"stop": (ADD,), "f": (0xB4000040, RET, ("bl", "stop")), "table": (1, 2)}
        said, run = self.judged(functions, "f", ["--constant", f"price={PC + 16:#x}:8", "--never", "stop"], self.CONSTANT)
        self.assertNotIn("ERROR:", said)
        self.assertEqual(self.code, 0, said)
        self.assertIn("CONSTANTS OF THE PROGRAM FILE", said)
        self.assertIn(f"constant:{PC + 16}:1,0,0,0,2,0,0,0", run.call_args.args)

    def test_h_constant_lines_moved_short_form_with_sha256(self):
        import hashlib
        from . import constants
        raw100 = bytes((i * 37 + 13) & 0xff for i in range(100))
        lines = check.constant_lines([constants.Constant("big", 0x2400, raw100)], ["big"], moved=True)
        head = " ".join(f"{b:02x}" for b in raw100[:16])
        tail = " ".join(f"{b:02x}" for b in raw100[-4:])
        digest = hashlib.sha256(raw100).hexdigest()
        self.assertEqual(lines[1], f"  big at distance 0x2400 (in memory: base + 0x2400), 100 bytes: {head} ... {tail} (sha256 {digest})")
        self.assertIn("constants.py has checked", lines[2])
        # Exact 64-byte boundary: full bytes without sha256; 65 bytes uses short form with sha256.
        raw64 = bytes(range(64))
        self.assertNotIn("sha256", check.constant_lines([constants.Constant("c64", 0x2400, raw64)], ["c64"], moved=True)[1])
        raw65 = bytes(range(65))
        self.assertIn(f"(sha256 {hashlib.sha256(raw65).hexdigest()})",
                      check.constant_lines([constants.Constant("c65", 0x2400, raw65)], ["c65"], moved=True)[1])

    def test_a_callee_that_a_moved_function_does_not_reach(self):
        from . import test_shifted
        dyn = self.dir / "n.so"
        dyn.write_bytes(test_shifted.program((ADD, RET)))
        said, run = self.judged_again(dyn, "f", ["--callee", "g"], self.CONSTANT)
        self.assertIn("does not reach it", said)
        run.assert_not_called()

    def test_an_assumed_callee_brings_two_files_and_is_printed(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}
        answer = {"claim": "", "statement": "P → S", "example": "E", "definitions": [], "axioms": [], "replayed": 1,
                  "assumed": ["P"], "example_name": "OpenDoor.f.Example.satisfiable"}
        said, run = self.judged(functions, "f", ["--assumed", "g"], answer)
        compiled = [Path(str(c.args[2])).name for c in run.call_args_list if "--deps-json" not in c.args and not judges(c.args[0])]
        self.assertEqual(compiled, ["g.lean", "f.lean", "Paths.lean", "Paths.lean", "Proof.lean", "Example.lean"])
        self.assertEqual(run.call_args.args[-1], f"g:{PC}:{ADD},{RET}:1,1:assumed::0:no-data")
        self.assertIn("\nCHECKED, CONDITIONAL on g, NOT A PASS. Nobody has proved the assumption about g. If it is false, this result says NOTHING.\n"
                      "A new kernel accepts the proof of the statement above, which rests on the assumptions below.\n"
                      "Nobody has shown that the assumptions can be true.\nA condition inside the end of the statement isn't covered.\nASSUMED, NOT PROVED: P\nNobody has compared", said)
        self.assertIn("ASSUMED: its proof is not here", said)
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, True))
        answer["can_hold"] = True
        said, _ = self.judged(functions, "f", ["--assumed", "g"], answer)
        self.assertEqual((self.code, self.code.conditional), (check.OWN_STATEMENT, True))
        self.assertIn("\nCHECKED, CONDITIONAL on g, NOT A PASS: a new kernel accepts the proof of the statement above. The statement names "
                      "the assumptions below.\n"
                      "Shown in Example.can_hold: the assumptions are true for the code compared below, and a state exists in which all "
                      "conditions hold. So the statement holds without these assumptions. Give the callee with --callee to get it checked "
                      "that way.\nA condition inside the end of the statement isn't covered.\nASSUMED, shown in Example.can_hold: P\n", said)
        self.assertNotIn("NOT PROVED", said)
        self.assertNotIn("Nobody has proved the assumption", said)
        self.assertNotIn("says NOTHING", said)
        self.assertNotIn("can be true", said)
        self.assertRegex(said, r"\n  g at 0x[0-9a-f]+, 2 instructions, ASSUMED, shown in Example\.can_hold\n")
        self.assertNotIn("proof is not here", said)
        self.assertNotIn("\nCHECKED, NOT A PASS", said)

    def test_the_first_line_names_every_assumed_function_and_no_other(self):
        functions = {"g": (ADD, RET), "h": (RET,), "k": (ADD, RET), "p": (RET,), "f": (("bl", "g"), ("bl", "h"), ("bl", "k"), ("bl", "p"), RET)}
        answer = {"claim": "", "statement": "P → S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "assumed": ["P"]}
        said, _ = self.judged(functions, "f", ["--callee", "p", "--assumed", "g", "--assumed", "h", "--assumed", "k"], answer)
        self.assertIn("\nCHECKED, CONDITIONAL on g, h and k, NOT A PASS. Nobody has proved the assumptions about g, h and k. If one of them is false, this", said)
        said, _ = self.judged(functions, "f", ["--callee", "p", "--callee", "k", "--assumed", "g", "--assumed", "h"], answer)
        self.assertIn("\nCHECKED, CONDITIONAL on g and h, NOT A PASS. Nobody has proved the assumptions about g and h. If one of them is false, this", said)

    # fadd v0.4s, v1.4s, v2.4s; ld1 {v0.16b}, [x1]; fmov h0, w0; svc #0
    UNKNOWN = (0x4E22D420, 0x4C40C020, 0x1EE70000, 0xD4000001)
    # ldr q3, [sp]; str q3, [sp]; ldp q0, q1, [x1]; stp q0, q1, [x0]; ldur q0, [x1, #-16]; stur s0, [x0, #1]; movi v5.2d, #0;
    # fmov d0, x0; fmov x0, d0; str d8, [sp, #-16]!; eor v0.16b, v1.16b, v2.16b
    VECTOR = (0x3DC003E3, 0x3D8003E3, 0xAD400420, 0xAD000400, 0x3CDF0020, 0xBC001000, 0x6F00E405, 0x9E670000, 0x9E660000, 0xFC1F0FE8, 0x6E221C20)
    # msr fpcr, x0; msr fpsr, x0; msr dit, #1; sb
    SYSTEM = {0xD51B4400: "msr", 0xD51B4420: "msr", 0xD503415F: "msrImm", 0xD50330FF: "sb"}
    FALSE = " If an assumption is false, the statement says nothing."

    def followed(self, functions, assumed, given=None, never=()):
        """What check.follow finds, or its refusal."""
        try:
            return check.follow(self.elf(functions), assumed, given or assumed, never)
        except SystemExit as stop:
            return str(stop)

    def test_an_assumed_function_whose_code_can_break_the_assumption_is_refused(self):
        def said(*words):
            return self.followed({"g": (ADD, *words, RET), "f": (ADD, ("bl", "g"), RET)}, ["g"])
        for word in self.UNKNOWN:
            self.assertRegex(said(word), r"^ERROR: --assumed g: instruction 1 of g: the library has no name .* for example V0 to V31\." + self.FALSE + "$")
        for word in self.VECTOR:           # They have names in the listing. An assumption about V0 to V31 would still be false.
            self.assertRegex(said(word), r"^ERROR: --assumed g: instruction 1 of g: it uses a vector register\. .*--callee\." + self.FALSE + "$")
        for word, name in ((0xC8DFFC20, "ldar"), (0xD5033BBF, "dmb"), (0xF9800040, "prfmImm"), (0xD53BD040, "mrs")):
            self.assertRegex(said(word), rf"^ERROR: --assumed g: instruction 1 of g: assumed functions with this instruction \({name}\) are not supported yet.*--callee\." + self.FALSE + "$")
        for word, op in self.SYSTEM.items():
            self.assertEqual(said(word), f"ERROR: --assumed g: instruction 1 of g: this is a system instruction ({op}). The assumption "
                                         "promises a run without such an instruction, so it would be false." + self.FALSE)
        for word in (0xD61F0020, 0xD63F0020):                                                                           # br x1; blr x1
            self.assertIn("instruction 1 of g: this jump or call goes to an address in a register. Nobody can see here what runs there.", said(word))
        for word in (0x10000001, 0x90000001):                                                                           # adr x1; adrp x1
            self.assertIn("instruction 1 of g: it takes the address of something in the program file.", said(word))

    def test_an_assumed_function_may_contain_bti_but_not_sign_its_return_address(self):
        """Without this, a callee that listing.py can read since the step proofs for paciasp would pass, although no claim has the conditions."""
        for word, name in PROTECTION.items():
            with self.subTest(name=name):
                found = self.followed({"g": (word, ADD, RET), "f": (("bl", "g"), RET)}, ["g"])
                if name.startswith("bti"):
                    self.assertEqual(found, {"g": ([], [0], False)})
                    continue
                self.assertEqual(found, f"ERROR: --assumed g: instruction 0 of g: this is {name}, so g signs or checks its return address. The "
                                 "assumption promises that g comes back with x30 as before. With this instruction that holds only under the "
                                 "conditions in docs/MATRIX.md, \"Branch protection\", and no claim that can be assumed here has a place for "
                                 "them." + self.FALSE)
                # Also in a function that the assumed one reaches.
                deeper = self.followed({"h": (word, RET), "g": (("bl", "h"), RET), "f": (("bl", "g"), RET)}, ["g"], ["g", "h"])
                self.assertIn(f"instruction 0 of h: this is {name}, so h signs or checks its return address. The assumption promises that g ", deeper)

    def test_the_same_in_a_function_that_an_assumed_one_reaches(self):
        for word in (self.UNKNOWN[0], self.VECTOR[0], 0xD51B4400, 0xD63F0020, 0x90000001):
            functions = {"k": (word, RET), "h": (("bl", "k"), RET), "g": (ADD, ("bl", "h"), RET), "f": (("bl", "g"), RET)}
            for given in (["g"], ["g", "h"], ["g", "h", "k"]):          # Also if nobody named it. The deeper reason comes first.
                self.assertIn("ERROR: --assumed g: instruction 0 of k: ", self.followed(functions, ["g"], given))
        # The same code outside the assumed function is not its matter.
        functions = {"g": (ADD, RET), "h": (0xD53BD040, RET), "f": (("bl", "g"), ("bl", "h"), RET)}
        self.assertEqual(self.followed(functions, ["g"], ["g", "h"]), {"g": ([], [0], False)})

    def test_never_does_not_count_below_an_assumed_function(self):
        functions = {"v": (self.UNKNOWN[0], RET), "h": (ADD, ("bl", "v"), RET), "g": (("bl", "h"), RET), "f": (("bl", "g"), RET)}
        for never in ("v", f"{PC:#x}"):
            self.assertEqual(self.followed(functions, ["g"], ["g", "h"], [never]),
                             "ERROR: --assumed g: instruction 1 of h: it calls v, which is given with --never. Nobody proves for an assumed function "
                             "that no run comes there." + self.FALSE)
        # f itself may leave a call out: the statement is proved for f.
        self.assertEqual(self.followed(self.NEVER, ["g"], ["g"], ["stop"]), {"g": ([], [0], False)})

    def test_what_an_assumed_function_reaches_writes_and_touches(self):
        # k: mov x9, #7. h: str x0, [sp, #8]; mov x18, #7. g reaches both and itself writes x0 alone.
        functions = {"k": (0xD28000E9, RET), "h": (0xF90007E0, 0xD28000F2, ("bl", "k"), RET), "g": (ADD, ("bl", "h"), ("bl", "k"), RET),
                     "p": (ADD, RET), "f": (("bl", "g"), ("bl", "p"), RET)}
        found = self.followed(functions, ["g", "p"], ["g", "p", "h", "k"])
        self.assertEqual((sorted(found["g"][0]), *found["g"][1:]), (["h", "k"], [0, 9, 18, 30], True))
        self.assertEqual(found["p"], ([], [0], False))
        # Two that call each other end, too. paths.reached refuses them.
        self.assertEqual(self.followed({"g": (("bl", "h"), RET), "h": (("bl", "g"), RET)}, ["g"], ["g", "h"]), {"g": (["h"], [30], False)})

    def test_an_assumed_function_must_return_and_its_writes_must_be_known(self):
        def said(*words):
            return self.followed({"g": words, "f": (("bl", "g"), RET)}, ["g"], ["g", "f"])
        PAST = ("instruction 1 of g: this is the last instruction of the function, and it is no return and no jump. So the function may run on "
                "behind it. Nobody can see here what runs there." + self.FALSE)
        self.assertEqual(said(0xDAC01009, RET), {"g": ([], [9], False)})                                                    # clz x9, x0
        entry_of = listing.entry_of                                                                                         # As if its registers were unknown:
        with mock.patch.object(listing, "entry_of", lambda row: None if row.tag == "clz" else entry_of(row)):
            self.assertEqual(said(0xDAC01009, RET), "ERROR: --assumed g: instruction 0 of g: the library does not say which registers this instruction "
                             "(clz) writes. Nobody can see here whether it changes something that the assumption promises to keep." + self.FALSE)
        self.assertEqual(said(ADD, 0xD65F0120), "ERROR: --assumed g: instruction 1 of g: it returns through another register than x30. The assumption "
                         "promises a return to the caller, and nobody can see here where this one goes." + self.FALSE)      # ret x9
        for last in (ADD, 0xB4FFFFE0, ("bl", "f")):                                                                         # cbz x0, the first
            self.assertEqual(said(ADD, last), "ERROR: --assumed g: " + PAST)
        self.assertEqual(said(ADD, 0x14000000), "ERROR: --assumed g: no way through g leads to a return. The assumption promises that the function "
                         "returns, so it would be false." + self.FALSE)                                                     # b to itself
        self.assertEqual(said(ADD, 0xB4000000, RET), {"g": ([], [0], False)})                                               # A loop with a way out.
        self.assertEqual(said(RET, 0xD65F0120), {"g": ([], [], False)})                                                     # Code that no way reaches.
        # A stack guard ends in a call that is given with --never. That is the reason to name.
        self.assertIn("ERROR: --assumed g: instruction 2 of g: it calls k, which is given with --never.",
                      self.followed({"k": (ADD, RET), "g": (0xB4000040, RET, ("bl", "k")), "f": (("bl", "g"), RET)}, ["g"], ["g", "k"], never=("k",)))
        # The same one function deeper.
        self.assertIn("ERROR: --assumed g: no way through k leads to a return.",
                      self.followed({"k": (0x14000000,), "g": (("bl", "k"), RET), "f": (("bl", "g"), RET)}, ["g"], ["g", "k"]))

    def test_a_register_that_is_saved_and_restored_is_not_written(self):
        SAVE, LOAD, MOV = 0xA9BE4FF4, 0xA8C24FF4, 0xD28000F3       # stp x20, x19, [sp, #-32]!; ldp x20, x19, [sp], #32; mov x19, #7
        def wrote(*words):
            return self.followed({"k": (ADD, RET), "g": (*words, RET), "f": (("bl", "g"), RET)}, ["g"], ["g", "k"])["g"][1]
        self.assertEqual(wrote(SAVE, MOV, LOAD), [])
        self.assertEqual(wrote(MOV), [19])
        self.assertEqual(wrote(SAVE, MOV), [19])                                           # Saved, but not restored.
        self.assertEqual(wrote(MOV, 0xF9400013), [19])                                     # ldr x19, [x0]: not from the stack.
        self.assertEqual(wrote(0xA9BF7BFD, ("bl", "k"), 0xA8C17BFD), [0])                  # stp x29, x30; bl k; ldp x29, x30
        self.assertEqual(wrote(("bl", "k")), [0, 30])

    def test_check_follows_assumed_functions_and_tells_the_judge(self):
        answer = {"claim": "", "statement": "P → S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "assumed": ["P"]}
        bad = {"g": (0xD63F0020, RET), "f": (("bl", "g"), RET)}
        said, run = self.judged(bad, "f", ["--assumed", "g"], answer)
        self.assertIn("ERROR: --assumed g: instruction 0 of g: this jump or call", said)
        run.assert_not_called()
        said, run = self.judged({"h": (0xF90007E0, 0xD28000E9, RET), "g": (("bl", "h"), RET), "f": (("bl", "g"), RET)}, "f",
                                ["--assumed", "g", "--callee", "h"], answer)
        self.assertIn("CONDITIONAL on g, NOT A PASS", said)
        self.assertRegex(run.call_args.args[-2], ":proved$")
        self.assertRegex(run.call_args.args[-1], "^g:.*:1,1:assumed:h:9,30:data$")

    def test_the_judge_reads_what_check_gives(self):
        judge = (check.ROOT / "tools/open_door/judge.lean").read_text(encoding="utf-8")
        self.assertIn('| [n, _, _, _, "assumed", r, w, d] =>', judge)
        # Each of the claims has the parameters by which the judge finds the list of called codes and the registers kept.
        texts = "".join(f.read_text(encoding="utf-8") for f in (check.ROOT / "CertiFFI/Card/Entry/CallSafety").glob("*.lean"))
        for claim in ("Scalar", "Calls", "ArrayCalls", "Works", "Chained", "Certified", "WorksVector", "CertifiedVector"):
            head, = [h for h in re.findall(rf"^(?:def|structure) {claim} (\([^=]*?) : Prop (?::=|where)$", texts, re.M) if "(f : Code)" in h]
            self.assertRegex(head, r"\(reaches : List Code\)", claim)
            self.assertRegex(head, r"\((?:\w+ )*kept(?: \w+)* : Nat\)", claim)

    def test_the_claim_for_vector_registers_needs_result_without_such_an_instruction_too(self):
        answer = {"claim": check.CLAIMS + "Memory.WorksVector", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], answer)
        self.assertIn("NOT CHECKED: the statement about f is the library's claim for functions with vector registers", said)
        self.assertIn("add --result none, --result integer or --result pointer", said)
        said, _ = self.judged({"f": (ADD, RET)}, "f", ["--result", "integer"], answer)
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn("You said with --result: integer.", said)

    def test_a_call_without_callee_is_named_as_not_compared(self):
        functions = {"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        said, _ = self.judged(functions, "f", [], answer)
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn("The function calls g at instruction 1. Its code was not compared.", said)
        said, _ = self.judged(functions, "g", [], answer)
        self.assertNotIn("The function calls", said)


    NEVER = {"stop": (ADD,), "g": (ADD, RET),                         # f: cbz x0, 3; bl g; ret; bl stop (the last one)
             "f": (0xB4000060, ("bl", "g"), RET, ("bl", "stop"))}

    SAID = "There is no theorem for a run of f that takes a way left out"

    def test_never_leaves_out_the_ways_to_the_call_and_names_them(self):
        elf = self.elf(self.NEVER)
        self.assertEqual(paths.reached(elf, "f", ["g"], ["stop"])[::2], (["g"], {("f", 3): ("stop", PC)}))
        lines, target = paths.write(elf, "f", [], self.dir / "out", callees=["g"], never=["stop"])
        self.assertEqual(lines[0], "LEFT OUT: the way 0 3 comes to the call of stop at instruction 3. Branches on it: 0 -> 3 (cbz)")
        self.assertIn(self.SAID, lines[1])
        self.assertEqual([line.split(",")[0] for line in lines if line.startswith("path")],
                         ["path0: from 0 to the call of g at 1", "path1: from 2 to return at 2"])
        self.assertIn("path1", target.read_text())
        self.assertNotIn("path2", target.read_text())

    def test_without_callees_every_way_to_a_call_is_left_out_and_named_first(self):
        elf = self.elf({"stop": (ADD,), "f": (0xB4000040, RET, ("bl", "stop"))}, {"halt": "stop"})
        for options, name in (((), "halt or stop"), (("stop",), "stop"), (("halt",), "halt")):
            lines, _ = paths.write(elf, "f", [], self.dir / "out", never=options)
            self.assertEqual(lines[0], f"LEFT OUT: the way 0 2 comes to the call of {name} at instruction 2. Branches on it: 0 -> 2 (cbz)")
            self.assertIn(self.SAID, lines[1])
            self.assertTrue(lines[2].startswith("path0: from 0 to return at 1"))
        self.assertIn("names of one address", self.refused(elf, "f", ["halt"], ["stop"]))

    def test_a_tail_call_on_a_side_way_is_left_out(self):              # cbz x0, 2; ret; b stop
        elf = self.elf({"stop": (ADD, RET), "f": (0xB4000040, RET, 0x14000000 | (-4 & 0x3FFFFFF))})
        lines, _ = paths.write(elf, "f", [], self.dir / "out")
        self.assertIn("comes to the call of stop at instruction 2", lines[0])

    def test_a_cut_at_a_call_ends_the_way_there_and_starts_behind_it(self):
        elf = self.elf({"g": (ADD, RET), "f": (ADD, ("bl", "g"), ADD, RET)})
        lines, _ = paths.write(elf, "f", [1], self.dir / "out")
        text = "\n".join(lines)
        self.assertNotIn("LEFT OUT", text)
        self.assertIn("from 0 to the call of g at 1", text)
        self.assertIn("from 2 to return at 3", text)

    def test_flags_on_a_way_left_out_do_not_stop_paths(self):          # cbz x0, 2; ret; b 3; b.eq 4; bl stop
        elf = self.elf({"stop": (ADD,), "f": (0xB4000040, RET, 0x14000001, 0x54000020, ("bl", "stop"))})
        self.assertIn("LEFT OUT: the way 0 2 3 4", paths.write(elf, "f", [], self.dir / "out")[0][0])

    def test_an_address_without_a_name_is_left_out_as_a_number(self):  # cbz x0, 2; ret; bl to no function's entry
        elf = self.elf({"g": (ADD, ADD, RET), "f": (0xB4000040, RET, 0x94000000 | (-4 & 0x3FFFFFF))})
        lines, _ = paths.write(elf, "f", [], self.dir / "out")
        self.assertIn(f"comes to the call of {PC + 4:#x} at instruction 2", lines[0])
        only = self.elf({"g": (ADD, ADD, RET), "f": (0x94000000 | (-2 & 0x3FFFFFF), RET)})
        with self.assertRaises(SystemExit) as stop:
            paths.write(only, "f", [], self.dir / "out")
        self.assertIn(f"{PC + 4:#x} at instruction 0. If you need the call, add --cut 1", str(stop.exception))

    def test_never_is_refused_where_it_says_nothing(self):
        elf = self.elf(self.NEVER)
        self.assertIn("add --callee stop, or --never stop", self.refused(elf, "f", ["g"]))
        self.assertIn("--never x: no call of it in f, g", self.refused(elf, "f", ["g"], ["stop", "x"]))
        self.assertIn("with --callee and with --never", self.refused(elf, "f", ["g"], ["g"]))

    def test_check_names_the_calls_left_out_in_the_first_lines(self):
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        inner = {"stop": (ADD,), "g": (0xB4000040, RET, ("bl", "stop")), "f": (ADD, ("bl", "g"), RET)}
        for functions, options, first in ((self.NEVER, ["--callee", "g", "--never", "stop"], "The function calls stop at instruction 3."),
                                          (inner, ["--callee", "g", "--never", "stop"], "The callee g calls stop at instruction 2."),
                                          ({"g": (ADD, RET), "f": (ADD, ("bl", "g"), RET)}, [], "The function calls g at instruction 1.")):
            said, run = self.judged(functions, "f", options, answer)
            self.assertTrue(said.startswith(first + " Its code was not compared.\nThe statement says something about runs that come to such a call only if it names the code of the called function or assumes what that function does."), said)
            self.assertEqual(said.count("The statement says nothing about an input that its conditions leave out"), 2)   # first and last
            self.assertIn(first, said.split("CHECKED, NOT A PASS")[1])
            self.assertNotIn("stop", " ".join(map(str, run.call_args.args)))

    def test_a_function_that_calls_itself_is_named_as_such(self):    # cbz x0, 3; add; ret; bl f; ret
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        said, _ = self.judged({"f": (0xB4000060, ADD, RET, ("bl", "f"), RET)}, "f", [], answer)
        self.assertTrue(said.startswith("The function calls itself at instruction 3.\nThe statement says something"), said)
        self.assertNotIn("not compared", said)

    def test_a_call_at_instruction_0_gets_no_advice_to_cut_there(self):    # bl g; add; ret, with a cut behind the call
        elf = self.elf({"g": (ADD, RET), "f": (("bl", "g"), ADD, RET)})
        text = "\n".join(paths.write(elf, "f", [1], self.dir / "out")[0])
        self.assertIn("For the call at 0, give --callee g.", text)
        self.assertNotIn("--cut", text)

    def test_a_call_through_a_register_is_named(self):                 # blr x8
        BLR = 0xD63F0100
        answer = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1}
        line = "Instruction {} of {} calls or jumps to an address in a register. The tool does not know where it leads, and no code was compared for it."
        said, _ = self.judged({"f": (ADD, BLR, RET)}, "f", [], answer)
        self.assertIn(line.format(1, "f"), said)
        said, _ = self.judged({"g": (ADD, RET), "f": (("bl", "g"), BLR, RET)}, "f", ["--callee", "g"], answer)
        self.assertIn(line.format(1, "f"), said)
        said, _ = self.judged({"g": (BLR, RET), "f": (ADD, ("bl", "g"), RET)}, "f", ["--callee", "g"], answer)
        self.assertIn(line.format(0, "g"), said)
        self.assertNotIn("of f calls or jumps", said)
        said, _ = self.judged({"f": (ADD, RET)}, "f", [], answer)
        self.assertNotIn("in a register", said)

    def test_an_unknown_instruction_is_named_before_the_calls(self):    # udf #0 beside a bl
        elf = self.elf({"g": (ADD, RET), "f": (0, ("bl", "g"), RET)})
        said = self.refused(elf, "f", ["g"])
        self.assertIn("no name for an instruction of f", said)
        self.assertNotIn("does not reach", said)


    def test_without_callees_a_tail_call_is_named_as_such(self):         # b g at the end
        elf = self.elf({"g": (ADD, RET), "f": (ADD, 0x14000000 | (-3 & 0x3FFFFFF))})
        with self.assertRaises(SystemExit) as stop:
            paths.write(elf, "f", [], self.dir / "out")
        self.assertIn("tail call", str(stop.exception))
        self.assertIn("add --callee g, or --cut 1", str(stop.exception))


    def test_signed_caller_bl_word_key_and_walk_gen_defaults(self):
        from dataclasses import replace
        from walk_gen.safety import compose, linked, word_checks
        signed = (0xD503233F, 0xA9BF7BFD, ("bl", "g"), 0xA8C17BFD, 0xD50323BF, RET)
        elf = self.elf({"g": (0xD503233F, 0xD50323BF, RET), "f": signed})
        lines, target = paths.write(elf, "f", [], self.dir / "out_s", callees=["g"])
        self.assertIn("SignedCall.callWorksSignedKeepKey, using word_key 2 to keep Pac.SameKey", chr(10).join(lines))
        self.assertIn("abbrev keyWords : List Nat := [0, 1, 2, 3, 4, 5]", target.read_text())
        # Defaults of compose.Program and word_checks stay identical when keep_key is not asked for.
        fn = linked.load_image(elf, ["g", "f"], frozenset(), by_hand=True)["f"]
        default_prog = paths.program(fn.rows, [0, 2, 3], frozenset({2}))
        self.assertFalse(default_prog.keep_key)
        self.assertIn("abbrev keyWords : List Nat := [0, 1, 3, 4]", word_checks.theorems(default_prog))
        kept_prog = replace(default_prog, keep_key=True)
        self.assertIn("abbrev keyWords : List Nat := [0, 1, 2, 3, 4, 5]", word_checks.theorems(kept_prog))
        fn_u = linked.load_image(self.elf({"u": (ADD, RET)}), ["u"], frozenset())["u"]
        self.assertNotIn("keyWords", word_checks.theorems(paths.program(fn_u.rows, [0])))

    def test_called_functions_in_a_moved_file(self):
        from .test_shifted import TEXT, bl, b_to, multi_program, plt_stub, GOT, FREE, RELATIVE
        # Valid moved ELF: f calls g
        data = multi_program([
            ("g", TEXT, (ADD, RET), 0x12, 1),
            ("f", TEXT + 0x10, (ADD, bl(TEXT + 0x14, TEXT), RET), 0x12, 1),
        ])
        elf = self.dir / "moved_call.elf"
        elf.write_bytes(data)
        for fn in ("g", "f"):
            (self.dir / f"OpenDoor/{fn}").mkdir(parents=True, exist_ok=True)
            for part in check.PARTS:
                (self.dir / f"OpenDoor/{fn}/{part}.lean").write_text("-- nothing\n")
            (self.dir / f"OpenDoor/{fn}.lean").write_text(check.written(elf, fn)[0])
        answer = {"claim": check.CLAIMS + "Memory.WorksSigned", "statement": "S", "example": "E",
                  "definitions": [], "axioms": [], "replayed": 1,
                  "callees": [{"theorem": "OpenDoor.g.result", "claim": check.CLAIMS + "Memory.Works",
                               "statement": "G", "shown_by": "can_hold", "left_out": []}]}
        said, run = self.judged_again(elf, "f", ["--callee", "g"], answer)
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn("anywhere", run.call_args.args)
        self.assertIn(f"g:{TEXT}:{ADD},{RET}:1,1:proved", run.call_args.args)
        self.assertIn(f"  f at {TEXT + 0x10:#x} in the file, base + {TEXT + 0x10:#x} in memory, 3 instructions", said)
        self.assertIn(f"  g at {TEXT:#x} in the file, base + {TEXT:#x} in memory, 2 instructions", said)
        self.assertIn("FOR EVERY LOAD ADDRESS.", said)
        self.assertIn("QARMA3", said)
        # Signing lines also appear when only the callee signs
        callee_signs = {**answer, "claim": check.CLAIMS + "Memory.Works",
                        "callees": [{**answer["callees"][0], "claim": check.CLAIMS + "Memory.WorksSigned"}]}
        said, _ = self.judged_again(elf, "f", ["--callee", "g"], callee_signs)
        self.assertIn("QARMA3", said)
        # Without --callee, check refuses a call in a moved file
        said, run = self.judged_again(elf, "f", [], answer)
        self.assertIn("which was not given with --callee", said)
        run.assert_not_called()
        # paths.write works on a moved file with --callee, and refuses --never
        lines, _ = paths.write(elf, "f", [], self.dir / "out", callees=["g"])
        self.assertIn("call at 1: bl g", "\n".join(lines))
        with self.assertRaises(SystemExit) as stop:
            paths.write(elf, "f", [], self.dir / "out", never=["g"])
        self.assertIn("every way through f comes to a call that is left out", str(stop.exception))
        said, run = self.judged_again(elf, "f", ["--never", "g"], answer)
        self.assertRegex(said, r"the judging program did not answer for everything that was asked|the joint claim is not opened yet for a program that can be loaded at any address")
        # Each unsupported call kind in a moved file is refused by check with its own reason
        stub_at, slot = TEXT + 0x800, GOT + 0x18
        bad_elfs = [
            ("plt", multi_program([("f", TEXT, (bl(TEXT, stub_at), RET), 0x12, 1)],
                                  jmprel=((slot, 1026, 0, 0),),
                                  extra_chunks=[(stub_at, struct.pack("<3I", *plt_stub(stub_at, slot)))]),
             [], "stub for another library"),
            ("unnamed", multi_program([("f", TEXT, (bl(TEXT, TEXT + 0x100), RET), 0x12, 1)]),
             [], "without a function name"),
            ("blr", multi_program([("f", TEXT, (0xD63F0200, RET), 0x12, 1)]),
             [], r"through a register"),
            ("tail", multi_program([("g", TEXT, (ADD, RET), 0x12, 1), ("f", TEXT + 0x10, (ADD, b_to(TEXT + 0x14, TEXT)), 0x12, 1)]),
             [], r"leaves the function by a plain branch \(a tail call\) to g, which was not given with --callee|reaches g: add --callee g"),
            ("rec", multi_program([("f", TEXT, (bl(TEXT, TEXT), RET), 0x12, 1)]),
             [], "calls itself"),
            ("ifunc", multi_program([("pick", TEXT, (ADD, RET), 0x1a, 1), ("f", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1)]),
             ["--callee", "pick"], "GNU_IFUNC"),
        ]
        for label, raw, args, why in bad_elfs:
            with self.subTest(label=label):
                bad = self.dir / f"bad_{label}.elf"
                bad.write_bytes(raw)
                said, run = self.judged_again(bad, "f", args, answer)
                self.assertRegex(said, why)
                run.assert_not_called()

    def test_paths_over_calls_mentions_signed_rules(self):
        half_lines = paths.over_calls("add_two", {3: "inc"}, ["add_two"])
        self.assertIn("Memory.WorksSigned", half_lines[0])
        self.assertIn("SignedCall.callWorksKeepKey", half_lines[0])
        both_lines = paths.over_calls("add_two", {3: "inc"}, ["add_two", "inc"])
        self.assertIn("Memory.WorksSigned", both_lines[0])
        self.assertIn("SignedCall.callWorksSignedKeepKey", both_lines[0])
        callee_only = paths.over_calls("caller", {1: "inc"}, ["inc"])
        self.assertIn("Memory.WorksSigned", callee_only[0])
        self.assertIn("SignedCall.callWorksSignedKeepKey", callee_only[0])



if __name__ == "__main__":
    unittest.main()
