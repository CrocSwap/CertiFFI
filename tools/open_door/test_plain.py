# SPDX-License-Identifier: Apache-2.0
"""Plain step equations. Set RB_LEAN and RB_LEAN_PATH to include the Lean test."""
import contextlib
import io
import os
import re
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
UMULH = 0x9BC27C24  # umulh x4, x1, x2
# One of each kind, with a part of the value that its theorem in Plain.lean shows.
VALUES = {
    0xEA02003F: "some (FlagValue.logical (s.g[1] &&& s.g[2]))",              # tst x1, x2
    0xDA82B423: "if condHolds 11 (s.fl.getD 0#4) then s.g[1] else -s.g[2]",  # csneg x3, x1, x2, lt
    UMULH: "((s.g[1].setWidth 128 * s.g[2].setWidth 128) >>> 64).setWidth 64",
    0xBA040066: "CompareValue.carried",                                      # adcs x6, x3, x4
    0x9A0500C7: "+ if condHolds 2#4",                                        # adc x7, x6, x5
    0x93C720C8: "BitVec.extractLsb' 8 64 (",                                 # extr x8, x6, x7, #8
    0x9AC22109: " <<< (",                                                    # lsl x9, x8, x2
    0x9AC4092A: " / ",                                                       # udiv x10, x9, x4
    0x9B04A54B: " - ",                                                       # msub x11, x10, x4, x9
    0x6A2A0D6C: "&&& ~~~(",                                                  # bics w12, w11, w10, lsl #3
    0xCA8C0D80: "sshiftRight 3",                                             # eor x0, x12, x12, asr #3
}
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

    def test_pair_load_moves_its_base_register(self):
        # ldp x1, x2, [x0], #16; ldp x3, x4, [x0], #-16; ldp w5, w6, [x0], #8; ldp x7, x8, [sp], #16
        text, log = self.emit([0xA8C10801, 0xA8FF1003, 0x28C11805, 0xA8C123E7, RET])
        self.assertIn("4 plain, 0 not plain", log)
        for i, move in enumerate(("setIfInBounds 0 (s.g[0] + 16#64), s.sp,", "setIfInBounds 0 (s.g[0] - 16#64), s.sp,", "setIfInBounds 0 (s.g[0] + 8#64), s.sp,", "(s.sp + 16#64),")):
            with self.subTest(i=i):
                shown = text.split(f"\ntheorem plain{i} ")[1].split(") =\n")[1].split(" := ")[0]
                self.assertIn(move, shown)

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

    def test_values_of_more_instructions(self):
        text, log = self.emit([*VALUES, RET])
        self.assertIn(f"{len(VALUES)} plain, 0 not plain", log)
        self.assertNotIn("No plain form", text)
        for i, (word, value) in enumerate(VALUES.items()):
            with self.subTest(word=hex(word)):
                self.assertIn(value, text.split(f"\ntheorem plain{i} ")[1].split(" := ")[0])

    def test_what_stays_as_paths_writes_it(self):
        # The model computes `lsr #0` as `lsl #0`. Division with the zero register has no plain form.
        text, log = self.emit([0x8B410020, 0x9ADF0C20, RET])      # add x0, x1, x1, lsr #0; sdiv x0, x1, xzr
        self.assertIn("t.g[1] + t.g[1]", text)
        self.assertIn("1 plain, 1 not plain", log)
        self.assertIn("NOT PLAIN: instruction 1 (sdiv)", log)

    def test_says_which_instructions_it_did_not_write(self):
        _, log = self.emit([ADD8, 0x4EA28420, 0x910003FD, RET])               # add v0.4s, v1.4s, v2.4s between two ordinary ones
        self.assertIn("2 plain, 0 not plain (different instructions, each counted once)", log)
        self.assertIn("NOT HERE: instruction 1: vector registers", log)
        self.assertIn("NOT HERE: instruction 3: the return", log)
        self.assertEqual(log.count("NOT HERE"), 2)
        _, log = self.emit([ADD8, ADD8, RET])
        self.assertEqual(log.count("NOT HERE"), 1)

    @unittest.skipUnless(os.environ.get("RB_LEAN") and os.environ.get("RB_LEAN_PATH"), "needs Lean")
    def test_lean_rejects_wrong_addend(self):
        def lean(file):
            return subprocess.run([os.environ["RB_LEAN"], "-j1", "-o", str(file.with_suffix(".olean")), str(file)],
                                  cwd=self.root, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  env=dict(os.environ, LEAN_PATH=f"{self.root}:{os.environ['RB_LEAN_PATH']}"))

        words = [CMP, BNE, ADD8, REV, *VALUES, RET]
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

        def swapped(row, raw, data):
            fields, proof = original(row, raw, data)
            if row.word == UMULH:
                fields["g"] = fields["g"].replace("s.g[2]", "s.g[3]")
            return fields, proof

        with mock.patch.object(plain, "effect", swapped):
            bad, _ = self.emit(words)
        self.assertNotEqual(good, bad)
        result = lean(self.folder / "Plain.lean")
        self.assertNotEqual(0, result.returncode)
        first = min(int(n) for n in re.findall(r"Plain\.lean:(\d+):\d+: error:", result.stdout))
        self.assertIn("umulh", "\n".join(bad.split("\n")[:first]).rsplit("\ntheorem ", 1)[1] + bad.split("\n")[first - 1])


if __name__ == "__main__":
    unittest.main()
