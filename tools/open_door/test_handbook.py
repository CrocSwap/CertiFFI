# SPDX-License-Identifier: Apache-2.0
"""Tests of handbook.py without Lean: every Lean file below docs/ stands in its table once, and what it calls red is red."""
import hashlib
import pathlib
import re
import subprocess
import tempfile
import unittest
from unittest import mock

from . import check, handbook


class Table(unittest.TestCase):
    def test_every_lean_file_of_docs_has_one_row(self):
        self.assertEqual(handbook.table_faults(), [])

    def test_a_new_file_is_red(self):
        with tempfile.TemporaryDirectory() as new:
            docs = pathlib.Path(new)
            for f in [*handbook.lean_files(), "examples/new_one/Proof.lean", "../elsewhere/Loose.lean"]:
                (docs / "by-hand" / f).parent.mkdir(parents=True, exist_ok=True)
                (docs / "by-hand" / f).touch()
            faults = handbook.table_faults(docs)
        self.assertEqual(len(faults), 2)
        self.assertIn("examples/new_one/Proof.lean", " ".join(faults))
        self.assertIn("Loose.lean", " ".join(faults))

    def test_a_row_without_a_file_is_red(self):
        with mock.patch.dict(handbook.RUNS, {"gone": ("none.elf", "", "", (), "checked")}):
            self.assertEqual(handbook.table_faults(), ["row gone: no Lean file belongs to it", "row gone: nobody builds none.elf"])

    def test_options_of_a_called_function_with_a_row_of_its_own_are_red(self):
        row = handbook.RUNS["copy4_ok"]
        with mock.patch.dict(handbook.RUNS, {"copy4_ok": (*row[:3], ("copy4 --cut 2",), row[4])}):
            self.assertEqual(handbook.table_faults(), ["row copy4_ok: copy4 has a row of its own, so its options here are not read"])

    def test_the_listing_gets_every_name_that_it_asks_for(self):
        """`listing` refuses an address in the program file that no option names. The row gives the options once, for `paths`; those that both know must reach both."""
        for name, (elf, options, _, _, _) in handbook.RUNS.items():
            run, asked = handbook.Run(pathlib.Path("out"), False, "lean", []), {}
            with self.subTest(name), mock.patch.object(run, "tool", side_effect=lambda log, tool, *more, **_: asked.setdefault(tool, more) and None or (0, "")):
                run.written("work", "log", elf, name, options)
                for flag in ("--constant", "--any-address", "--variable"):
                    self.assertEqual(asked["listing"].count(flag), asked["paths"].count(flag), flag)
        self.assertIn("--variable", handbook.RUNS["cell"][1])

    def test_each_example_with_a_letter_has_a_known_end(self):
        for name, (_, _, options, _, end) in handbook.RUNS.items():
            with self.subTest(name):
                self.assertIn(end, (*handbook.ENDS, None))
                self.assertFalse(end is None and options)

    def test_a_claim_for_vector_registers_has_a_result(self):
        """`check` refuses such a function without --result, before Lean starts. The proof names the claim, so the table can be compared without gcc.
        Not seen: a function with vector instructions whose statement is its own or uses another claim."""
        claims, seen = re.compile(rf"\b({'|'.join(c.rsplit('.', 1)[1] for c in sorted(check.VECTOR))})\b"), []
        for name, (_, _, options, callees, end) in handbook.RUNS.items():
            if end and any(claims.search(f.read_text(encoding="utf-8")) for fn in (name, *(c.split()[0] for c in callees)) for f in (handbook.EXAMPLES / fn).glob("*.lean")):
                seen.append(name)
                with self.subTest(name):
                    self.assertRegex(options, rf"--result ({'|'.join(check.RESULTS)})\b")
        self.assertIn("copy4", seen)


class Index(unittest.TestCase):
    """The row for the two commands of chapter 7, with a stand-in for them."""
    def line(self, *answers):
        with tempfile.TemporaryDirectory() as new:
            run, given = handbook.Run(pathlib.Path(new), False, "lean", []), iter(answers)
            with mock.patch.object(run, "tool", lambda *more, **wrap: next(given)), mock.patch("builtins.print"):
                run.one("index", ())
        return run.lines[0]

    def test_it_is_green_only_if_both_commands_work(self):
        self.assertEqual(self.line((0, "index: 9 names, core list: 3"), (0, "-- theorem\n1 found")), "ok  index | build and find: exit 0")
        self.assertRegex(self.line((1, "ValueError: core.txt names what the library does not have")), "^RED index .*exit 1, 'ValueError: core.txt names")
        self.assertTrue(self.line((0, "index: 9 names, core list: 3"), (0, "0 found")).startswith("RED index"))
        self.assertTrue(self.line((0, ""), (1, "")).startswith("RED index"))


class ByHand(unittest.TestCase):
    """The row for tools.walk_gen.safety.matrix --by-hand, with a small repository of its own and a stand-in for the tool."""
    def lines(self, answer="PASS  Demo.power.certified\nThe proof came from outside and was checked. The model was not judged.\n", status=0, dirty=False, repository=True, builds=None, linked=False):
        self.seen = {}
        with tempfile.TemporaryDirectory() as new:
            tree, out = pathlib.Path(new).resolve() / "tree", pathlib.Path(new).resolve() / "out"
            for f, text in (("docs/by-hand/examples/power/power.lean", "-- the file\n"), (".gitignore", ".lake\n"), (".lake/build/lib/lean/CertiFFI/Programs/Old.olean", "old"),
                            (".lake/build/lib/lean/CertiFFI/Card.olean", "card"), (".lake/build/ir/CertiFFI/Card.c", "c"), (".lake/packages/Std/a", "a"), (".lake/packages/Std/.lake/build/lib/lean/Std.olean", "std")):
                (tree / f).parent.mkdir(parents=True, exist_ok=True)
                (tree / f).write_text(text)
            if linked:
                (tree / ".lake").rename(out.parent / "elsewhere")
                (tree / ".lake").mkdir()
                for part in ("build", "packages"):
                    (tree / ".lake" / part).symlink_to(out.parent / "elsewhere" / part)
            if repository:
                for command in (["init", "-q"], ["add", "."], ["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "t"]):
                    subprocess.run(["git", *command], cwd=tree, check=True)
            if dirty:
                (tree / "docs/by-hand/examples/power/power.lean").write_text("-- another\n")
            (out / "programs").mkdir(parents=True)
            (out / "programs/power.elf").write_bytes(b"program")
            run = handbook.Run(out, False, "lean", [])
            real = run.command

            def command(log, given, cwd=None, env=None):
                if given[0] == "git":
                    return real(log, given, cwd=cwd)
                built = pathlib.Path(cwd) / ".lake/build/lib/lean/CertiFFI"
                (built / "Programs/New.olean").write_text("new")
                if builds:
                    (pathlib.Path(cwd) / builds).write_text("built again")
                self.seen = {"given": given, "cwd": cwd, "read": [(built / f).read_text() for f in ("Card.olean", "Programs/Old.olean")], "packages": (pathlib.Path(cwd) / ".lake/packages/Std/a").read_text()}
                return status, answer
            examples = tree / "docs/by-hand/examples"
            with mock.patch.multiple(handbook, EXAMPLES=examples, HAND=examples.parent, ROOT=tree), mock.patch.object(run, "command", command), mock.patch("builtins.print"):
                run.one("power", ("nice",))
            self.library = sorted(f.name for f in (tree / ".lake/build/lib/lean/CertiFFI/Programs").iterdir())
            self.left = (out / "power/checkout").exists()
        return run.lines

    def test_right(self):
        line, = self.lines()
        self.assertTrue(line.startswith("ok  examples/power/power.lean | sha256 " + hashlib.sha256(b"-- the file\n").hexdigest() + " | matrix --by-hand: exit 0"), line)
        self.assertTrue(line.endswith(", no letter"), line)
        given = self.seen["given"]
        self.assertEqual([given[0], given[given.index("--author") + 1]], ["nice", pathlib.Path("docs/by-hand/examples/power/power.lean")])
        self.assertIn("--by-hand", given)

    def test_a_library_that_changes_is_red(self):
        """lake writes what it builds again through the links of the copy."""
        for file in (".lake/build/lib/lean/CertiFFI/Card.olean", ".lake/build/lib/lean/CertiFFI/Programs/Old.olean", ".lake/packages/Std/.lake/build/lib/lean/Std.olean"):
            for linked in (False, True):
                with self.subTest(file, linked=linked):
                    line, = self.lines(builds=file, linked=linked)
                    self.assertTrue(line.startswith("RED power: 1 files of the built library changed while this ran"), line)
                    self.assertTrue(self.left)

    def test_without_a_library_it_is_red(self):
        with tempfile.TemporaryDirectory() as new, mock.patch.object(handbook, "ROOT", pathlib.Path(new)), self.assertRaises(handbook.Red):
            handbook.built_files()

    def test_a_new_module_goes_into_the_copy(self):
        self.lines()
        self.assertEqual((self.seen["read"], self.seen["packages"]), (["card", "old"], "a"))
        self.assertEqual(self.library, ["Old.olean"])
        self.assertFalse(self.left)

    def test_every_other_answer_is_red(self):
        passed = "PASS  Demo.power.certified\n"
        for answer, status in ((passed, 0), ("NO PROOF YET\n", 0), (passed + handbook.FROM_OUTSIDE, 1), ("PASS  Demo.other.certified\n" + handbook.FROM_OUTSIDE, 0), ("", 0)):
            with self.subTest(answer=answer, status=status):
                line, = self.lines(answer, status)
                self.assertTrue(line.startswith("RED examples/power/power.lean"), line)

    def test_a_change_that_is_not_committed_is_red(self):
        line, = self.lines(dirty=True)
        self.assertTrue(line.startswith("RED power: this checkout has changes that are not committed"), line)
        self.assertEqual(self.seen, {})

    def test_without_git_it_is_red(self):
        line, = self.lines(repository=False)
        self.assertTrue(line.startswith("RED power: `git rev-parse` failed"), line)


class Order(unittest.TestCase):
    def test_imports_come_first(self):
        with tempfile.TemporaryDirectory() as new:
            folder = pathlib.Path(new)
            (folder / "OpenDoor/f").mkdir(parents=True)
            for name, text in (("OpenDoor/f/Example", "public import OpenDoor.f.Proof\n"), ("OpenDoor/f/Proof", "module\npublic import OpenDoor.f.Paths\nimport Lib.Other\n"),
                               ("OpenDoor/f/Paths", "public import OpenDoor.f\n"), ("OpenDoor/f", "module\n")):
                (folder / f"{name}.lean").write_text(text)
            self.assertEqual([str(f.relative_to(folder)) for f in handbook.in_order(folder)], ["OpenDoor/f.lean", "OpenDoor/f/Paths.lean", "OpenDoor/f/Proof.lean", "OpenDoor/f/Example.lean"])


class Ends(unittest.TestCase):
    """`one`, with stand-ins for gcc, the tools and Lean."""
    def lines(self, check=(0, "VERDICT: checked\n"), refused=None, whole=True, letter=True, name="total"):
        with tempfile.TemporaryDirectory() as new:
            out = pathlib.Path(new)
            (out / "programs").mkdir()
            program = out / "programs" / handbook.RUNS[name][0]
            program.write_bytes(b"program")
            examples = out / "tree/docs/by-hand/examples"
            (examples / name).mkdir(parents=True)
            (examples / name / "Proof.lean").write_text("module\n")
            (examples / name / "letter.md").write_text(hashlib.sha256(b"program" if letter else b"other").hexdigest())
            run = handbook.Run(out, whole, "lean", [])
            with mock.patch.multiple(handbook, EXAMPLES=examples, HAND=examples.parent, ROOT=out / "tree"), mock.patch.object(run, "tool", lambda log, tool, *a, wrap=(): check if tool == "check" else (0, "")), \
                    mock.patch.object(run, "compile", lambda *a: refused), mock.patch("builtins.print"):
                run.one(name, ())
            return run.lines

    def test_a_called_function_brings_its_own_files(self):
        with tempfile.TemporaryDirectory() as new:
            work, asked = pathlib.Path(new), []
            run = handbook.Run(work, False, "lean", [])
            with mock.patch.object(run, "written", lambda w, log, elf, fn, *more: asked.append(fn)):
                run.example("copy4_ok", work, None)
                run.example("given", work, None)
            self.assertEqual(asked, ["copy4", "copy4_ok", "twice", "given"])
            self.assertTrue((work / "OpenDoor/copy4/Proof.lean").exists() and (work / "OpenDoor/copy4_ok/Proof.lean").exists())
            self.assertFalse((work / "OpenDoor/twice").exists())

    def test_a_folder_below_short_is_the_function_of_its_last_part(self):
        """Its description reaches `memory` without --constant, which `memory` doesn't know, and `check` gets the name of the function."""
        with tempfile.TemporaryDirectory() as new:
            out, asked = pathlib.Path(new), []
            (out / "programs").mkdir()
            program = out / "programs/nums.elf"
            program.write_bytes(b"program")
            examples = out / "tree/docs/by-hand/examples"
            (examples / "short/pick").mkdir(parents=True)
            for name, text in (("Proof.lean", "module\n"), ("pick.mem", "memory"), ("letter.md", hashlib.sha256(b"program").hexdigest())):
                (examples / "short/pick" / name).write_text(text)
            run = handbook.Run(out, True, "lean", [])
            with mock.patch.multiple(handbook, EXAMPLES=examples, HAND=examples.parent, ROOT=out / "tree"), mock.patch("builtins.print"), \
                    mock.patch.object(run, "tool", lambda log, tool, *a, wrap=(): (asked.append((tool, [str(x) for x in a])), (0, "VERDICT: checked\n"))[1]):
                run.one("short/pick", ())
            self.assertTrue((out / "short/pick/OpenDoor/pick/Proof.lean").exists())
        self.assertEqual([tool for tool, _ in asked], ["listing", "paths", "memory", "check"])
        self.assertEqual(["--constant" in a for _, a in asked], [True, True, False, True])
        self.assertTrue(all(a[a.index("--function") + 1] == "pick" for _, a in asked))
        self.assertIn(str(examples / "short/pick/pick.mem"), asked[2][1])
        self.assertTrue(run.lines[0].startswith("ok  examples/short/pick/Proof.lean"))

    def test_what_listing_gets(self):
        for options, want in (("--cut 4 --cut 16", []), ("--library __errno_location --assumed step", []), ("--constant tab=0x56c:6 --cut 3", ["--constant", "tab=0x56c:6"]),
                              ("--any-address 0", ["--any-address", "0"]), ("--never __stack_chk_fail --cut 10", [])):
            with self.subTest(options):
                run, calls = handbook.Run(None, False, "lean", []), []
                with mock.patch.object(run, "tool", lambda log, tool, *a, wrap=(): (calls.append((tool, a)), (0, ""))[1]):
                    run.written("w", None, "p", "f", options)
                self.assertEqual(calls, [("listing", ("--elf", "p", "--function", "f", *want, "--out", "w")), ("paths", ("--elf", "p", "--function", "f", *options.split(), "--out", "w"))])

    def test_a_listing_that_fails_is_red(self):
        run = handbook.Run(None, False, "lean", [])
        with mock.patch.object(run, "tool", lambda *a, wrap=(): (2, "")), self.assertRaises(handbook.Red):
            run.written("w", None, "p", "f", "")

    def test_right(self):
        line, = self.lines()
        self.assertTrue(line.startswith("ok  examples/total/Proof.lean | sha256 " + hashlib.sha256(b"module\n").hexdigest()))

    def test_another_verdict_is_red(self):
        for said in ((1, "VERDICT: refused\n"), (4, "VERDICT: conditional\n"), (0, "")):
            with self.subTest(said):
                self.assertTrue(self.lines(check=said)[0].startswith("RED"))

    def test_conditional_where_the_table_says_so(self):
        self.assertTrue(self.lines(check=(4, "VERDICT: conditional\n"), name="soft")[0].startswith("ok "))
        self.assertTrue(self.lines(name="soft")[0].startswith("RED"))

    def test_a_statement_of_the_author(self):
        ends = "statement by the user, checked", "statement by the user, conditional"
        for name, good, bad in (("set_b", *ends), ("put", *reversed(ends))):
            self.assertTrue(self.lines(check=(6, f"VERDICT: {good}\n"), name=name)[0].startswith("ok "))
            for other in ((6, f"VERDICT: {bad}\n"), (0, f"VERDICT: {good}\n"), (0, "VERDICT: checked\n"), (4, "VERDICT: conditional\n")):
                with self.subTest(name, other=other):
                    self.assertTrue(self.lines(check=other, name=name)[0].startswith("RED"))

    def test_a_file_that_check_did_not_read_is_not_called_checked(self):
        said = "VERDICT: checked\n\nNOT CHECKED, because neither Proof nor Example of total imports it: OpenDoor/total/Proof.lean\n"
        for refused, begins, words in ((None, "ok ", "not read by check, because nothing imports it; compiled only"), ("OpenDoor/total/Proof.lean (exit 1)", "RED", "Lean refuses OpenDoor/total/Proof.lean (exit 1)")):
            with self.subTest(begins):
                line, = self.lines(check=(0, said), refused=refused)
                self.assertTrue(line.startswith(begins) and words in line and "exit 0" not in line, line)
        line, = self.lines(check=(1, said.replace("checked", "refused", 1)))
        self.assertTrue(line.startswith("RED") and "not compiled" in line, line)
        self.assertNotIn("not read by check", self.lines()[0])

    def test_a_file_that_lean_refuses_is_red(self):
        line, = self.lines(whole=False, refused="OpenDoor/total/Proof.lean (exit 1)")
        self.assertTrue(line.startswith("RED") and "Lean refuses OpenDoor/total/Proof.lean" in line)

    def test_another_program_than_the_letters_is_red(self):
        line, = self.lines(letter=False)
        self.assertTrue(line.startswith("RED total: the letter names another file"))


if __name__ == "__main__":
    unittest.main()
