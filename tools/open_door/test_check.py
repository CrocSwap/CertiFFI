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
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS as ENCODINGS
from walk_gen.safety import loop_memory

LDRW, LDP, LDRPOST, LDUR = 0xB9400000, 0xA9400001, 0xF8408401, 0xB8401000  # ldr w0, [x0]; ldp x1, x0, [x0]; ldr x1, [x0], #8; ldur w0, [x0, #1]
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
            for name in ("zero", "zero_back", "same", "other"):
                with self.subTest(name), self.assertRaises(ValueError):
                    paths.write(elf, name, [], folder)

    def test_the_generator_still_refuses_what_only_the_open_door_takes(self):
        for word in (0xF81E0FF3, 0xF84207F3, 0xB9000FE0, 0xB9400FE0):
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
        self.elf.write_bytes(program({"w": (LDRW, RET), "pair": (LDP, RET), "post": (LDRPOST, RET), "off": (LDUR, RET)}))

    def steps(self, name, loose):
        return paths.write(self.elf, name, [], self.dir, loose)[1].read_text(encoding="utf-8")

    def test_the_condition_on_the_address_goes_only_when_asked(self):
        for name, size, align in ("w", 4, 4), ("pair", 16, 8), ("post", 8, 8):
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
        for name, number, why in ("off", 0, "(ldur) is not a load"), ("w", 1, "(ret) is not a load"), ("w", 2, "instructions 0 to 1"), ("w", -1, "instructions 0 to 1"):
            with self.subTest(name=name, number=number):
                with self.assertRaises(ValueError) as stop:
                    self.steps(name, [number])
                self.assertIn(why, str(stop.exception))
                with self.assertRaises(SystemExit):
                    check.written(self.elf, name, [number])


if __name__ == "__main__":
    unittest.main()
