# SPDX-License-Identifier: Apache-2.0
"""Plain step equations. Set RB_LEAN and RB_LEAN_PATH to include the Lean test."""
import contextlib
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest import mock

from . import check, paths, plain, states
from .test_shifted import program, RET

ADD8 = 0x91002020   # add x0, x1, #8
CMP = 0x7100191F    # cmp w8, #6
BNE = 0x54000041    # b.ne .+8
REV = 0xDAC00C00    # rev x0, x0
CBZ = 0xB4000041    # cbz x1, .+8
LOAD = 0xF9400041   # ldr x1, [x2]
STORE = 0xF9000040  # str x0, [x2]


class Plain(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.elf = self.root / "input"
        self.folder = self.root / "OpenDoor" / "f"

    def emit(self, words, *options):
        self.elf.write_bytes(program(words))
        output = io.StringIO()
        with contextlib.redirect_stdout(output):
            plain.main(["--elf", str(self.elf), "--function", "f", "--out", str(self.root), *options])
        return (self.folder / "Plain.lean").read_text(), output.getvalue()

    def test_only_one_new_file_and_one_free_proof_per_word(self):
        words = [CBZ, ADD8, ADD8, RET]
        self.elf.write_bytes(program(words))
        _, target = paths.write(self.elf, "f", [], self.root)
        old = target.read_bytes()
        text, log = self.emit(words)
        self.assertIn("2 plain, 0 not plain", log)
        self.assertEqual(text, self.emit(words)[0])
        self.assertEqual(old, target.read_bytes())
        self.assertEqual({"Paths.lean", "Plain.lean"}, {p.name for p in self.folder.iterdir()})
        self.assertEqual(text.count("Transfer.addImm"), 1)
        self.assertIn("theorem guard0_iff", text)
        for truth in ("true", "false"):
            self.assertIn(f"(t.g[1] == 0#64) = {truth}", text)
        self.assertEqual(text.count("theorem after2_g "), 2)
        self.assertEqual(text.count("theorem after1_g "), 1)

    def test_load_parameters_and_store(self):
        text, log = self.emit([LOAD, STORE, LOAD, RET])
        self.assertIn("2 plain, 0 not plain", log)
        self.assertIn("(after1 img t d0).g.setIfInBounds 1 (d2)", text)
        self.assertIn("patch (after0 img t d0).V", text)
        for i in range(3):
            for field in ("g", "sp", "fl", "V"):
                self.assertIn(f"theorem after{i}_{field} ", text)
        last = text.split("theorem after2_g ")[1]
        self.assertNotIn("after0 ", last)

    def test_cut_and_fallback(self):
        text, log = self.emit([REV, ADD8, RET], "--cut", "1")
        self.assertIn("1 plain, 1 not plain", log)
        self.assertIn("-- No plain form for 0", text)
        self.assertIn("Reversal.Byte.value", text)
        self.assertIn("(after1 img t).g = t.g.setIfInBounds 0 (t.g[1] + 8#64)", text)
        self.assertIn("namespace path1", text)

    def test_pair_stores_expose_preserved_fields(self):
        text, log = self.emit([0xA9BE7BFD, 0xA9017FE1, 0xA8C27BFD, RET])
        self.assertIn("3 plain, 0 not plain", log)
        self.assertIn("Claim.Memory.saved_regs", text)
        self.assertIn("Claim.Memory.saved_sp", text)
        local = text.split("namespace path0")[1]
        self.assertNotIn("savePair", local)
        self.assertIn("(after0 img t).g = t.g", local)
        self.assertIn("(after0 img t).sp = (t.sp - 32#64)", local)
        self.assertIn("(after0 img t).fl = none", local)
        for part in ("g", "sp", "fl"):
            self.assertIn(f"(after1 img t).{part} = (after0 img t).{part}", local)
        self.assertIn("(after1 img t).sp + 32#64", local)

    def test_forwards_options_to_paths(self):
        extra = ["--library", "strlen", "--variable", "slot", "--future", "2"]
        with mock.patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 2)) as call:
            with self.assertRaises(SystemExit) as error:
                self.emit([ADD8, RET], *extra)
        self.assertEqual(error.exception.code, 2)
        cmd = call.call_args.args[0]
        self.assertIn(paths.__name__, cmd)
        self.assertEqual(cmd[-len(extra)-2:-2], extra)
        self.assertEqual(cmd[-2], "--out")
        self.assertNotEqual(Path(cmd[-1]), self.root)

    def test_rejects_states_before_writing(self):
        words = [ADD8, RET]
        self.elf.write_bytes(program(words))
        _, target = paths.write(self.elf, "f", [], self.root)
        with contextlib.redirect_stdout(io.StringIO()):
            states.main(["--function", "f", "--out", str(self.root)])
        original = target.read_bytes()
        with self.assertRaisesRegex(SystemExit, "states.*Run paths again"):
            self.emit(words)
        self.assertEqual(target.read_bytes(), original)
        self.assertFalse((self.folder / "Plain.lean").exists())

    def test_check_accepts_the_text(self):
        # `check` passes over the macro line only with an `open` directly behind it.
        self.emit([CMP, BNE, ADD8, LOAD, STORE, RET])
        (self.root / "OpenDoor" / "f.lean").touch()
        (self.folder / "Proof.lean").write_text("import OpenDoor.f.Plain\n")
        (self.folder / "Example.lean").write_text("import OpenDoor.f.Proof\n")
        paths.write(self.elf, "f", [], self.root)
        self.assertIn(self.folder / "Plain.lean", check.sources(self.root, "f"))

    def test_no_helper_theorems_of_the_states(self):
        # `rw [afterN]` and `simp only [afterN]` leave afterN.eq_1 in this file. Memory.lean has the same one, and `check` refuses a name declared twice.
        text, _ = self.emit([CMP, BNE, ADD8, LOAD, STORE, RET])
        self.assertIn("  delta after0\n", text)
        self.assertNotRegex(text, r"\b(?:rw|simp|dsimp|unfold)\b[^\n]*\[(?:[^\]\n]*, )?(?:path\d+\.)?(?:after\d+|out)[,\]]")

    def test_zero_shifts_and_offsets(self):
        text, _ = self.emit([0x8B010000, 0x910003FD, 0xF9000BF3, STORE, RET])
        local = text.split("namespace path0")[1]
        self.assertIn("t.g[0] + t.g[1]", local)
        self.assertIn("(after0 img t).sp", local)
        self.assertIn("(after1 img t).sp + 16#64", local)
        for noise in ("<<< 0", "+ 0#64", "BitVec.ofInt", "dsimp"):
            self.assertNotIn(noise, local)

    def test_keep_names_across_signed_frame(self):
        words = [0xD503233F, 0xA9BE7BFD, 0x910003FD, 0xA8C27BFD, 0xD50323BF, RET]
        text, log = self.emit(words)
        self.assertIn("5 plain, 0 not plain", log)
        self.assertIn("theorem plain0 (s : StateSnap) (lr0 : BitVec 64)", text)
        self.assertIn("theorem plain4 (s : StateSnap) (lr4 : BitVec 64)", text)
        self.assertIn("(after3 img t lr0 lo3 hi3).g.setIfInBounds 30 (lr4)", text)
        self.assertNotIn("dsimp", text)

    @unittest.skipUnless(os.environ.get("RB_LEAN") and os.environ.get("RB_LEAN_PATH"), "needs Lean")
    def test_lean_rejects_wrong_addend(self):
        def lean(file):
            return subprocess.run([os.environ["RB_LEAN"], "-j1", "-o", str(file.with_suffix(".olean")), str(file)],
                                  cwd=self.root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  env=dict(os.environ, LEAN_PATH=f"{self.root}:{os.environ['RB_LEAN_PATH']}"))

        words = [CMP, BNE, ADD8, REV, RET]
        good, _ = self.emit(words)
        _, target = paths.write(self.elf, "f", [], self.root)
        for file in (target, self.folder / "Plain.lean"):
            result = lean(file)
            self.assertEqual(0, result.returncode, result.stdout)
        # Corrupt the value at its source, leaving the machine expression and proof alone.
        original = plain.effect

        def wrong(row, raw, data):
            fields, proof = original(row, raw, data)
            if row.word == ADD8:
                fields["g"] = fields["g"].replace("+ 8#64", "+ 9#64")
            return fields, proof

        with mock.patch.object(plain, "effect", wrong):
            bad, _ = self.emit(words)
        self.assertNotEqual(good, bad)
        self.assertEqual(good, bad.replace("+ 9#64", "+ 8#64"))
        result = lean(self.folder / "Plain.lean")
        self.assertNotEqual(0, result.returncode)
        self.assertRegex(result.stdout, r"Plain\.lean:\d+:\d+: error:")
        self.assertIn("9#64", result.stdout)


if __name__ == "__main__":
    unittest.main()
