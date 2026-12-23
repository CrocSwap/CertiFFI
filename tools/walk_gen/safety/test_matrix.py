# SPDX-License-Identifier: Apache-2.0
"""Test the public command contract on synthetic declarations and probe logs."""
from contextlib import redirect_stdout
from io import StringIO
import os
import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

from . import certification, matrix
from .compose import Gap
from .loop_paths import Path as Segment
from .matrix import author, author_errors, check_probes, record_command, run_case, summary


class MatrixTests(unittest.TestCase):
    def test_word_reduction_precedes_reordering(self):
        source = """abbrev U32 := BitVec 32
layout Unit from image using AAPCS64
certify Unit.f (a : U32 @ x3) (b : U32 @ x2) returns U32 @ x1 frame 0 keeps abi
  models calculate"""
        first = author(source, "Test", 1)[0]
        self.assertIn(source, first)
        self.assertIn("(try unfold Unit.f.branchTaken Unit.f.onTaken Unit.f.onFall);", first)
        self.assertIn("simp only [calculate,", first)
        for rule in ("overflowClamp", "wideClamp", "lowChoose", "signedLow"):
            self.assertLess(first.index("SignedValue." + rule), first.index("BitVec.add_comm"))
        self.assertNotIn("SignedValue.", author(source + " by rfl", "Test", 2)[0])

    def test_author(self):
        for array in (True, False):
            text = "layout Demo from image using AAPCS64\n"
            arg = "xs : roArray U @ x0 length x1" if array else "x : U @ x0"
            text += f"certify Demo.a ({arg}) returns x0 frame 0 keeps abi\n"
            if array:
                text += "  loop xs.prefix p => total p\n"
            text += "  models total\n"
            source, layout, name, arr = author(text, "Test", 1)
            self.assertEqual((layout, name, arr), ("Demo", "a", array))
            self.assertIn(text, source)
            self.assertEqual("scalarValue" in source, not array)
            self.assertEqual("by all_goals first | rfl | simp" in source, array)
            self.assertEqual("by all_goals simp" in source, not array)
            for lemma in ("mask_low", "low_sub", "low_or", "low_const"):
                self.assertEqual("CertiFFI.Card.Entry.CallSafety.Scalar." + lemma in source,
                                 not array)
            self.assertEqual("CertiFFI.Card.Walk.WordResult.low_widen" in source, not array)
            for term in ("Scalar.mask_low", "Scalar.shiftFactor", "BitVec.or_comm", "<;> first | rfl | grind only | skip"):
                self.assertEqual(term in source, not array)
                self.assertNotIn(term, author(text+"  by rfl", "Test", 2)[0])
            with self.assertRaises(ValueError):
                author(text+"  by rfl", "Test", 1)
            with self.assertRaises(ValueError):
                author(text, "Test", 2)
            self.assertTrue(author(text+"  by rfl", "Test", 2)[0].endswith("by rfl"))

    def test_generation_gap_precedes_proof(self):
        path = Segment("skip", (0, 3, 4), ((0, 3),))
        gap = Gap(0, "cbz", "array fold", "unproved empty result", paths=(path,))
        with TemporaryDirectory() as tmp:
            out = Path(tmp)
            source = out / "Input.lean"
            source.write_text("layout Demo from image using AAPCS64\n"
                              "certify Demo.a (xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                              "  loop xs.prefix p => total p\n  models total by rfl\n")
            report = {"sources": {}, "commands": {}}
            with patch.object(certification, "generate", side_effect=gap):
                run_case(out / "sample.elf", source, 2, out, "Test", out / "tmp", report)
        self.assertEqual(report["status"], "gap")
        self.assertEqual(report["stage"], "generate")
        self.assertEqual(report["commands"], {})
        self.assertIn("before checking the value proof", report["reason"])
        self.assertIn("skip path [0 → 3 → 4]", report["reason"])
        self.assertEqual(report["gap"]["paths"], [{"kind": "skip", "words": [0, 3, 4]}])

    def test_preflight_before_toolchain(self):
        declaration = ("layout Demo from image using AAPCS64\n"
                       "certify Demo.bump (x : U @ x0) returns x0 frame 0 keeps abi\n"
                       "  models plusOne\n")
        cases = (
            (declaration.replace("from image", "from wrong"), "declaration", "layout Demo"),
            (declaration.replace("frame 0", "frame 8"), "declaration", "frameless"),
            (declaration.replace("x : U @ x0", "xs : roArray Mystery @ x0 length x1"),
             "declaration", "unknown array element 'Mystery'"),
            (declaration.replace("x : U @ x0", "xs : roArray U @ x0 length x1"),
             "declaration", "expected loop xs.prefix"),
            (declaration.replace("x : U @ x0", "x : U @ x0) (y : U8 @ x0"),
             "declaration", "distinct X0"),
            (declaration.replace("x : U @ x0", "x : U @ x2) (y : U8 @ x0"),
             "generate", "ELF64"),
            (declaration, "generate", "ELF64"),
        )
        with TemporaryDirectory() as tmp, patch("subprocess.run") as run:
            out = Path(tmp)
            elf, source = out / "bad.elf", out / "Author.lean"
            elf.write_bytes(b"invalid")
            for text, stage, reason in cases:
                with self.subTest(stage=stage, reason=reason):
                    source.write_text(text)
                    report = {"sources": {}, "commands": {}}
                    run_case(elf, source, 1, out, "Test", out/"tmp", report)
                    self.assertEqual(report["stage"], stage)
                    self.assertIn(reason, report["reason"])
                    self.assertFalse(report["sources"])
            source.write_text(declaration)
            report = {"sources": {}, "commands": {}}
            with patch.object(certification, "generate",
                              side_effect=[{}, ValueError("no room for data")]):
                run_case(elf, source, 1, out, "Test", out/"tmp", report)
            self.assertEqual(report["stage"], "witness generation")
            self.assertEqual(report["status"], "gap")
            self.assertIn("before checking the value proof", report["reason"])
            self.assertFalse(report["sources"])
            run.assert_not_called()

    def test_author_diagnostics(self):
        header = "error: CertiFFI/Programs/Test/Author.lean:8:0: unsolved goals"
        goal = "case step\nx : BitVec 64\n⊢ x + 1 =\n    f x"
        text = (f"warning: unrelated\ntrace: replay\n{header}\n{goal}\n"
                "warning: Author.lean:8:1: unused simp\nmore noise\n"
                "Some required targets logged failures:\n- Test.Author\nerror: build failed\n")
        detail = header + "\n" + goal
        self.assertEqual(author_errors(text), detail)
        self.assertFalse(author_errors(text.replace("Test/Author", "Test/Paths")))
        direct = "/tmp/Test/Author.lean:5:53: error: unsolved goals\n" + goal
        self.assertEqual(author_errors(direct + "\n/tmp/Test/Author.lean:6:1: warning: unused"),
                         direct)
        self.assertFalse(author_errors(direct.replace("Author.lean", "Image.lean")))
        self.assertLess(len(author_errors(header + "\n" + "x"*20000)), 12100)
        report = {"commands": {}, "status": "command_failed", "stage": "Author", "attempt": 1}
        console = StringIO()
        with TemporaryDirectory() as tmp, redirect_stdout(console):
            out = Path(tmp)
            with self.assertRaises(RuntimeError):
                record_command(out, "Author", [sys.executable, "-c",
                               f"print({text!r}, end=''); raise SystemExit(1)"], report)
            self.assertEqual((out / "Author.log").read_text(), text)
            self.assertEqual((out / report["author_errors"]).read_text(), detail + "\n")
            print(summary(report))
            self.assertIn("Value goal for pass 2", console.getvalue())
            self.assertIn("⊢ x + 1 =\n    f x", console.getvalue())
            self.assertNotIn("case step", console.getvalue())
            self.assertNotIn("Author.lean", console.getvalue())
            self.assertNotIn("more noise", console.getvalue())
            self.assertIn("Unsolved author goal", summary({**report, "attempt": 2}))

    def test_summary_distinguishes_tool_failure_and_certificates(self):
        for error, expected in (("error: Test/Gen/Image.lean:12:0: unsolved goals", "Tool limit"),
                                ("Test/Gen/Image.lean:12:0: error: unknown identifier", "Tool limit"),
                                ("error: build failed", "toolchain or resource")):
            report = dict(stage="Gen.Image", status="command_failed", commands={})
            with TemporaryDirectory() as tmp, self.assertRaises(RuntimeError):
                record_command(Path(tmp), "Gen.Image", [sys.executable, "-c",
                               f"print({error!r}); raise SystemExit(1)"], report)
            self.assertIn(expected, summary(report))
            self.assertIn("cannot fix", summary(report))
        for abi in ("array", "scalar"):
            text = summary(dict(stage="complete", status="pass", layout="Unit", symbol="test", abi=abi))
            for fragment in ("Unit.test.certified", "there is a run", "Safe", "CodeDet",
                             "X30", "2^55", "Concrete witnesses"):
                self.assertIn(fragment, text)
            self.assertEqual("readable" in text, abi == "array")

    def test_exact_probes(self):
        key = "Example.Concrete.demo.scalarCase.witnessed"
        text = f"'{key}' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
        self.assertEqual(check_probes(text, [key])[key], ["Classical.choice","Quot.sound","propext"])
        self.assertEqual(check_probes(f"'{key}' does not depend on any axioms", [key])[key], [])
        for log in ("", text*2, text.replace("propext", "sorryAx"),
                    text.replace("Example", "Unexpected"), text.replace("]", "")):
            with self.assertRaises(ValueError):
                check_probes(log, [key])

    def test_active_run_is_untouched(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            co = root / "checkout"
            co.mkdir()
            old = os.getcwd()
            os.chdir(co)
            try:
                argv = ["matrix", "--head", "h", "--elf", "in.elf", "--author", "in.lean",
                        "--out", str(root / "evidence")]
                with Path("lakefile.toml").open("w") as owner, patch.object(sys, "argv", argv), \
                        patch.object(matrix, "inventory") as inventory, redirect_stdout(StringIO()):
                    matrix.fcntl.flock(owner, matrix.fcntl.LOCK_EX)
                    self.assertEqual(matrix.main(), 1)
                    inventory.assert_not_called()
                    self.assertIn("another matrix run", (root / "evidence/result.json").read_text())
            finally:
                os.chdir(old)

    def test_interrupted_run(self):
        with TemporaryDirectory() as tmp:
            base = Path(tmp).resolve()
            folder, out = base / "MatrixTest", base / "out"
            out.mkdir()
            (folder / "Gen").mkdir(parents=True)
            source = folder / "Gen/Image.lean"
            source.write_text("old")
            with patch.object(matrix.subprocess, "check_output", return_value=b"tracked"):
                with self.assertRaisesRegex(ValueError, "tracked"):
                    matrix.prepare_folder(folder, out)
            with patch.object(matrix.subprocess, "check_output", return_value=b""):
                other = folder / "notes"
                other.write_text("keep")
                with self.assertRaisesRegex(ValueError, "unexpected"):
                    matrix.prepare_folder(folder, out)
                other.unlink()
                link = folder / "Author.lean"
                link.symlink_to(source)
                with self.assertRaisesRegex(ValueError, "unexpected"):
                    matrix.prepare_folder(folder, out)
                link.unlink()
                matrix.prepare_folder(folder, out)
                self.assertEqual(list(folder.iterdir()), [])
                self.assertEqual((out / "interrupted/Gen/Image.lean").read_text(), "old")
