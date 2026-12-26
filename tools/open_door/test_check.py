# SPDX-License-Identifier: Apache-2.0
"""Tests of check.py and paths.py without Lean. What judge.lean refuses is tried by tricks.py, which needs Lean."""
import contextlib
import io
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, paths
from .test_open_door import ADD, PC, RET, program

SUBS, BNE = 0xF1000400, 0x54FFFFE1                       # subs x0, x0, #1; b.ne to the instruction before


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
        with mock.patch.object(check, "run", side_effect=list(answers)) as run, mock.patch.object(sys, "argv", argv), \
                contextlib.redirect_stdout(out):
            try:
                check.main()
            except SystemExit as stop:
                return str(stop), run
        return out.getvalue(), run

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
                     "sorry", "by native_decide", "set_option debug.skipKernelTC true", "unsafe def x", "syntax \"x\" : term"):
            proof.write_text(f"theorem x : True := trivial\n{word}\n")
            self.assertIn("contains `", self.ends(check.sources, self.dir, "f"), word)
        proof.write_text("theorem elaborate : macros.syntax = x.axiom := by decide +kernel -- my_macro\n")
        self.assertEqual(len(check.sources(self.dir, "f")), 4)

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

    def test_old_compiled_files_do_not_count(self):
        for name in ("Proof.olean", "Proof.olean.private"):
            (self.parts / name).write_bytes(b"old")
        self.main((1, "error"))
        self.assertEqual([p.name for p in self.parts.glob("*.olean*")], [])

    def test_judge_decides(self):
        good = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": ["propext"], "replayed": 1}
        said, run = self.main(*[(0, "")] * 4, (0, "noise\n" + json.dumps(good)))
        self.assertIn("CHECKED, NOT A PASS", said)
        self.assertIn("not one of the library's claims about this code", said)
        self.assertEqual(run.call_args.args[-4:], (str(self.dir), str(PC), f"{ADD},{RET}", "1,1"))
        for answer in ((1, json.dumps(good)), (0, '{"failed": "no"}'), (1, '{"failed": "no"}'), (0, ""), (1, "crash")):
            said, _ = self.main(*[(0, "")] * 4, answer)
            self.assertTrue(said.startswith("NOT CHECKED"), said)
        self.assertTrue(self.main((0, ""), (1, "error"))[0].startswith("NOT CHECKED"))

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


if __name__ == "__main__":
    unittest.main()
