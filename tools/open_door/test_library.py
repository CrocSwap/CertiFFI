# SPDX-License-Identifier: Apache-2.0
"""Tests of `check --library` without Lean. What judge.lean refuses is tried by tricks_library.py, which needs Lean."""
import contextlib
import io
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, listing, paths, tricks_library      # First: it puts tools/ on the path.
from .test_check import laid
from .test_open_door import ADD, PC, RET
from walk_gen.safety import test_flags
from tools.open_door.test_check import judges, without_lean  # noqa: E402

TWO = {"memcpy": (ADD, RET), "f": (ADD, ("bl", "memcpy"), ADD, ("bl", "memcpy"), RET)}
F = PC + 8                                       # the address of f
ANSWER = {"claim": "", "statement": "S", "example": "E", "definitions": [], "axioms": [], "replayed": 1, "can_hold": True,
          "library": [{"contract": "memcpy", "address": PC, "sites": [F + 4, F + 12], "premise": "AssumedAt memcpy E room s ...",
                       "room": "room", "about_room": ["room % 16 = 0"]}],
          "machine": ["E = mine"]}


def setUpModule():
    without_lean()


class LibraryTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name).resolve()

    def elf(self, data):
        path = self.dir / "p.elf"
        path.write_bytes(data)
        return path

    def calls(self, data, name, *chosen):
        """What library_calls finds, or why it refuses."""
        try:
            return check.library_calls(self.elf(data), name, chosen)
        except SystemExit as stop:
            return str(stop)

    def check(self, functions, name, options, answer, lean=("--lean", "lean")):
        elf = self.elf(laid(functions))
        (self.dir / "OpenDoor" / name).mkdir(parents=True)
        for part in check.PARTS:
            (self.dir / "OpenDoor" / name / f"{part}.lean").write_text("-- nothing\n")
        (self.dir / "OpenDoor" / f"{name}.lean").write_text(check.written(elf, name)[0])
        out, argv = io.StringIO(), ["check", "--elf", str(elf), "--function", name, "--dir", str(self.dir), *lean, *options]
        with mock.patch.object(check, "run", side_effect=lambda *a: (0, json.dumps(answer) if judges(a[0]) else '{"imports": [{"errors": [], "result": {"imports": []}}]}')) as run, \
                mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(out):
            try:
                self.code = check.main()
            except SystemExit as stop:
                return out.getvalue() + str(stop), run
        return out.getvalue(), run

    def test_address_and_all_calls_come_from_the_program_file(self):
        self.assertEqual(self.calls(laid(TWO), "f", "memcpy"), {"memcpy": ("memcpy", PC, "a function with this name", [1, 3])})
        other = {"copy": TWO["memcpy"], "f": (ADD, ("bl", "copy"), RET)}
        self.assertEqual(self.calls(laid(other), "f", "copy=memcpy")["copy"][0], "memcpy")
        self.assertEqual(self.calls(laid(TWO), "f"), {})

    def test_what_is_refused(self):
        self.assertIn("contracts for memcpy, memset, memcmp only", self.calls(laid(TWO), "f", "strlen"))
        self.assertIn("contracts for memcpy, memset, memcmp only", self.calls(laid(TWO), "f", "memcpy=memmove"))
        self.assertIn("given twice", self.calls(laid(TWO), "f", "memcpy", "memcpy=memset"))
        self.assertIn("shows no call of memset in f", self.calls(laid(TWO), "f", "memcpy", "memset"))
        self.assertIn("names of one address", self.calls(laid(TWO, {"alias": "memcpy"}), "f", "memcpy", "alias=memcpy"))
        tail = {"memcpy": (ADD, RET), "f": (ADD, 0x14000000 | (-3 & 0x3FFFFFF))}
        self.assertIn("a tail call", self.calls(laid(tail), "f", "memcpy"))

    def test_the_stub_of_an_ifunc_is_named_and_a_stub_of_the_loader_is_refused(self):
        found = self.calls(test_flags.program(), "top", "memset")
        self.assertEqual(found["memset"][:2] + (found["memset"][3],), ("memset", test_flags.BASE + 0x300, [0]))
        self.assertIn("IFUNC", found["memset"][2])
        said = self.calls(test_flags.program(kind=1026), "top", "memset")          # R_AARCH64_JUMP_SLOT
        self.assertIn("may run the loader, and then the assumption is false. Link it with -static", said)

    def test_the_verdict_names_the_function_and_never_looks_like_a_pass(self):
        said, run = self.check(TWO, "f", ["--library", "memcpy"], ANSWER)
        self.assertEqual(run.call_args.args[-1], f"library:memcpy:{PC}:{F + 4},{F + 12}")
        self.assertTrue(said.startswith(f"ASSUMED, NOT PROVED: what memcpy at {PC:#x} does. f calls it at instruction 1, 3.\n"), said)
        self.assertIn(f"\nCHECKED, CONDITIONAL on memcpy at {PC:#x}, NOT A PASS. Nobody has proved the assumption about memcpy. If it is false, "
                      "this result says NOTHING.\n", said)
        self.assertEqual(self.code, check.OWN_STATEMENT)
        self.assertEqual(self.code.lines()[-1], "VERDICT: statement by the user, conditional")
        self.assertIn(check.REPEATED, said)
        self.assertIn("\nASSUMED, NOT PROVED: AssumedAt memcpy E room s ...\n", said)
        self.assertIn("Bytes below the stack pointer that may be different when it returns: room.", said)
        self.assertIn("Condition on it: room % 16 = 0", said)
        self.assertIn("A further condition of the statement, on the machine or its memory plan: E = mine\n", said)
        self.assertIn("These are all BL instructions of f to this address. A call through a register isn't among them", said)
        self.assertIn("- Every run. What the statement says is shown only if the assumptions above hold. ", said)
        self.assertEqual(said.count("Interrupted calls. On Linux an interrupt can come at any time."), 1)
        self.assertIn("Nothing here shows that the function is constant-time.", said)
        self.assertIn("which rests on the assumptions below.\n", said)
        self.assertIn("A condition inside the end isn't covered.", said)
        self.assertIn("It does not show that the assumptions hold for the code in this program file", said)
        self.assertNotIn("CHECKED, NOT A PASS", said)

    def test_a_judge_that_says_nothing_about_the_assumption_is_no_yes(self):
        said, _ = self.check(TWO, "f", ["--library", "memcpy"], {**ANSWER, "library": []})
        self.assertIn("NOT CHECKED", said)
        self.assertNotIn("CONDITIONAL", said)

    def test_a_program_whose_table_for_the_loader_is_unclear_gets_one_line(self):
        data = bytearray(laid(TWO))
        data[int.from_bytes(data[32:40], "little")] = 2          # PT_DYNAMIC in place of PT_LOAD
        elf = self.elf(bytes(data))
        with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--library", "memcpy"]), \
                self.assertRaises(SystemExit) as stop:
            check.main()
        self.assertRegex(str(stop.exception), r"^ERROR: .+\. This check must be sure what the loader writes into this program")
        self.assertIn("linked with -static -no-pie", str(stop.exception))

    def test_lake_is_asked_for_what_the_four_files_import(self):
        with mock.patch.object(check, "lean_command", return_value=("lean", [])) as asked:
            said, _ = self.check(TWO, "f", ["--library", "memcpy"], ANSWER, lean=())
        self.assertIn("CHECKED, CONDITIONAL on memcpy", said)
        self.assertEqual([str(p).split("/given/")[1] for p in asked.call_args.args[1]],
                         ["OpenDoor/f.lean", *(f"OpenDoor/f/{part}.lean" for part in check.PARTS)])

    def last_lines(self, data, name, cuts=(), *options):
        """What listing and paths really print at the end for a program file, and whether check takes --library memcpy or memset."""
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "p.elf"
            elf.write_bytes(data)
            with contextlib.redirect_stdout(io.StringIO()) as listed:
                listing.main(["--elf", str(elf), "--function", name, "--out", folder])
            argv = ["paths", "--elf", str(elf), "--function", name, "--out", folder, *(x for c in cuts for x in ("--cut", str(c))), *options]
            with mock.patch("sys.argv", argv), contextlib.redirect_stdout(io.StringIO()) as written:
                try:
                    paths.main()
                except SystemExit as why:
                    print(why)
            taken = []
            for given in ("memcpy", "memset"):
                with contextlib.suppress(SystemExit):
                    taken += check.library_calls(elf, name, [given])
            return listed.getvalue().splitlines()[-1], written.getvalue().splitlines()[-1], taken

    def test_the_hint_on_the_c_library_agrees_with_the_check(self):
        at_13 = "there is --library, see chapter 13."
        tail = (" At instruction 1 it calls memcpy by a plain branch at its end (a tail call). Give it with --callee and a proof of its own; --assumed "
                "and --library support that only with the joint claim (docs/by-hand/joint-claim.md). The compiler option -fno-optimize-sibling-calls can avoid it; that is another program, so ask first.")
        code = {"memcpy": (ADD, RET), "f": (ADD, 0x94000000 | (-3 & 0x3FFFFFF), RET)}
        listed, last, taken = self.last_lines(laid(code), "f", [1])
        self.assertEqual(taken, ["memcpy"])
        self.assertIn(at_13, listed)
        self.assertNotIn("see --assumed", listed)
        self.assertIn("see chapters 4, 6 to 10 and 13 of docs/by-hand/README.md. The closest finished example is in docs/by-hand/examples/put.", last)
        self.assertTrue(last.endswith(" --library memcpy"), last)
        for options in (["--callee", "memcpy"], ["--never", "memcpy"]):
            self.assertNotIn("--library", self.last_lines(laid(code), "f", [1], *options)[1])
        # A tail call: check --library refuses it, so no hint may lead there.
        listed, last, taken = self.last_lines(laid(code | {"f": (ADD, 0x14000000 | (-3 & 0x3FFFFFF))}), "f", [1])
        self.assertEqual(taken, [])
        self.assertTrue(listed.endswith(tail), listed)
        self.assertIn(tail + " Then run: ", last)
        self.assertNotIn("--library", listed.replace(tail, "") + last.replace(tail, ""))
        # A static C library: the BL goes to the linker's stub of an IFUNC, which has no name of its own.
        data = bytearray(test_flags.program())
        struct.pack_into("<3I", data, 0x200, ADD, 0x94000000 | (0x300 - 0x204) // 4, RET)
        size = struct.pack("<QQ", test_flags.BASE + 0x200, 8)
        self.assertEqual(data.count(size), 1)
        data = bytes(data).replace(size, struct.pack("<QQ", test_flags.BASE + 0x200, 12))
        listed, last, taken = self.last_lines(data, "top", [1])
        self.assertEqual(taken, ["memset"])
        self.assertIn(at_13, listed)
        self.assertIn("examples/fill.", last)
        self.assertTrue(last.endswith(" --library memset"), last)

    def test_not_together_with_callees(self):
        said, run = self.check(TWO, "f", ["--library", "memcpy", "--callee", "memcpy"], ANSWER)
        self.assertIn("doesn't go together with --callee", said)
        self.assertFalse(run.called)

    def test_another_call_is_still_named(self):
        functions = {"memcpy": (ADD, RET), "g": (ADD, RET), "f": (("bl", "memcpy"), ("bl", "g"), RET)}
        said, _ = self.check(functions, "f", ["--library", "memcpy"], ANSWER)
        self.assertEqual(said.count("The function calls g at instruction 1. Its code was not compared."), 2)
        self.assertNotIn("The function calls memcpy", said)

    def test_each_trick_has_a_reason(self):
        for trick, (part, _, _, reason) in tricks_library.TRICKS.items():
            with self.subTest(trick):
                self.assertIn(part, (*check.PARTS, "Both"))
                self.assertGreater(len(reason), 3)


if __name__ == "__main__":
    unittest.main()
