# SPDX-License-Identifier: Apache-2.0
"""The acceptance program is compiled once for each run, from its own text, and nobody changes it on the way."""
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
import unittest
from unittest.mock import patch

from .compiled import BROKEN, CHANGED, CheckerError, Compiled

# Called as Lake is: `env lean -j1 --root=FOLDER -o OLEAN TEXT`. The text says what the stand-in does.
STAND_IN = """import os, pathlib, sys, time
olean, text = map(pathlib.Path, sys.argv[-2:])
words = text.read_text()
if "slow" in words:
    (olean.parent.parent / "pid").write_text(str(os.getpid()))
    time.sleep(60)
if "killed" in words:
    os.kill(os.getpid(), 9)
if "137" in words:
    sys.exit(137)
if "broken" in words:
    print("error: broken text"); sys.exit(1)
if "nothing" not in words:
    olean.write_bytes(b"form of " + words.encode())
"""


class CompiledTests(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name).resolve()
        (self.out / "lake.py").write_text(STAND_IN)
        self.text = self.out / "accept.lean"

    def start(self, words="def main := 1\n"):
        self.text.write_text(words)
        one = Compiled(self.text, self.out / "acceptance", [sys.executable, str(self.out / "lake.py")])
        self.addCleanup(lambda: one.process.poll() is None and one.end())
        return one

    def test_a_question_runs_the_compiled_form_of_the_text(self):
        one = self.start()
        report = {}
        one.finish(report)
        files = report["acceptance_files"]
        self.assertEqual(files[f"{one.name}.lean"], sha256(self.text.read_bytes()).hexdigest())
        command = one.question("model", "x")
        self.assertEqual(command[-4:], [str(self.out / "acceptance"), str(self.out / "acceptance/Run.lean"), "model", "x"])
        self.assertEqual((self.out / "acceptance/Run.lean").read_text(), f"import {one.name}\n")
        one.end()
        self.assertFalse((self.out / "acceptance").exists())

    def test_each_run_has_a_name_of_its_own(self):
        first = self.start()
        first.finish({})
        first.end()
        second = self.start()
        second.finish({})
        self.assertNotEqual(first.name, second.name)

    def test_no_question_before_the_check(self):
        one = self.start()
        with self.assertRaisesRegex(CheckerError, CHANGED):
            one.question("model")

    def test_a_change_after_the_check_stops_the_run(self):
        def edit(name):
            return lambda one: (one.folder / name.format(one.name)).write_bytes(b"other")
        for change in (edit("{}.olean"), edit("{}.lean"), edit("Run.lean"), edit("More.olean"),
                       lambda one: (one.folder / f"{one.name}.olean").unlink(), lambda one: (one.folder / "Init").mkdir(),
                       lambda one: (one.folder / "link").symlink_to(self.text)):
            one = self.start()
            one.finish({})
            one.question("model")
            change(one)
            with self.assertRaisesRegex(CheckerError, CHANGED):
                one.question("accept")
            one.end()
            self.assertTrue(one.folder.exists(), "the folder stays, so that one can look at it")
            shutil.rmtree(one.folder)

    def test_a_copy_that_is_not_the_text_stops_the_run(self):
        def other_text(one):
            self.text.write_text("def main := 2\n")
        for change in (other_text, lambda one: one.main.write_text("import Other\n"),
                       lambda one: (one.folder / "More.olean").write_bytes(b"")):
            one = self.start()
            one.process.wait()
            change(one)
            with self.assertRaisesRegex(CheckerError, CHANGED):
                one.finish({})
            one.end()
            shutil.rmtree(one.folder)

    def test_a_text_that_does_not_compile_stops_the_run(self):
        one = self.start("broken")
        with self.assertRaisesRegex(CheckerError, BROKEN):
            one.finish(report := {})
        one.end()
        self.assertEqual((report, (one.folder / "build.log").read_text()), ({}, "error: broken text\n"))
        shutil.rmtree(self.out / "acceptance")
        with self.assertRaisesRegex(CheckerError, CHANGED):
            self.start("nothing").finish({})

    def test_a_compiler_that_was_killed_is_named_as_stopped(self):
        """Signal 9, as from the kernel when memory runs out; and 137, as `lake env` gives it."""
        for words in ("killed", "137"):
            one = self.start(words)
            with self.assertRaises(RuntimeError):
                one.finish(report := {})
            self.assertEqual(list(report), ["stopped_after"])
            shutil.rmtree(one.folder)

    def test_the_end_of_the_run_stops_a_compiler_that_still_runs(self):
        one = self.start("slow")
        for _ in range(200):
            if (self.out / "pid").is_file() and (self.out / "pid").read_text():
                break
            time.sleep(0.05)
        pid = int((self.out / "pid").read_text())
        one.end()
        with self.assertRaises(ProcessLookupError):
            os.kill(pid, 0)
        self.assertFalse(one.folder.exists())

    def test_a_folder_that_cannot_be_removed_changes_no_result(self):
        one = self.start()
        one.finish({})
        with patch("shutil.os.rmdir", side_effect=OSError("not empty")), patch("shutil.os.unlink", side_effect=OSError("busy")):
            one.end()
        self.assertTrue(one.folder.exists())

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_with_lean_the_answers_are_those_of_the_text(self):
        self.text.write_text("import Lean\ndef main (args : List String) : IO UInt32 := do\n"
                             "  IO.println (Lean.toJson args).compress\n  return if args.length = 2 then 0 else 3\n")
        one = Compiled(self.text, self.out / "acceptance", [])  # `env` alone, so no project of Lake is needed.
        one.finish({})
        for args in (["accept", "a b"], ["accept"]):
            got = subprocess.run(one.question(*args), capture_output=True, text=True)
            told = subprocess.run(["lean", "--run", str(self.text), *args], capture_output=True, text=True)
            self.assertEqual((got.returncode, got.stdout), (told.returncode, told.stdout), got.stderr)
            self.assertEqual((got.returncode, json.loads(got.stdout)), (0 if len(args) == 2 else 3, args))
        one.end()

    @unittest.skipUnless(shutil.which("lean"), "needs Lean")
    def test_with_lean_a_module_of_the_same_name_in_another_folder_does_not_answer(self):
        """`lake env` puts the folders of the project in front of a given LEAN_PATH, as this stand-in does."""
        other, lake = self.out / "other", self.out / "lake"
        other.mkdir()
        lake.write_text(f'#!/bin/sh\nshift\nLEAN_PATH="{other}${{LEAN_PATH:+:$LEAN_PATH}}" exec "$@"\n')
        lake.chmod(0o755)
        self.text.write_text('def main : IO Unit := IO.println "ours"\n')
        one = Compiled(self.text, self.out / "acceptance", [str(lake)])
        one.finish({})
        foreign = other / f"{one.name}.lean"
        foreign.write_text('def main : IO Unit := IO.println "foreign"\n')
        subprocess.run(["lean", f"--root={other}", "-o", str(foreign.with_suffix(".olean")), str(foreign)], check=True)
        self.assertEqual(subprocess.run([str(lake), "env", "lean", "--run", str(one.main)], capture_output=True, text=True).stdout,
                         "foreign\n")
        self.assertEqual(subprocess.run(one.question(), capture_output=True, text=True).stdout, "ours\n")
        one.end()


if __name__ == "__main__":
    unittest.main()
