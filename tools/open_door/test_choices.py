# SPDX-License-Identifier: Apache-2.0
"""Name choices at the command boundary. The small programs are built in memory."""
import contextlib
import io
import json
from pathlib import Path
import shlex
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, joint, listing, memory, naming, paths, shifted, test_joint_files as joint_files, test_shared_libraries as libraries
from .test_check import compiler, without_lean
from .test_joint import ANSWER, FOUND
from .test_open_door import PAGE, PC, program
from .test_shifted import ADD, RET, TEXT, bl, multi_program, program as shared

SUB = 0xCB010000
TOP = TEXT + 0x20
LEFT = 'left_step from "step" in "left.c"'
RIGHT = 'right_step from "step" at 0x1010'
DESC = "memory (a : roArray U64 @ x0 length 1) (num : U64 @ x0) (other : U64 @ x1) returns U64 @ x0"


def pair(symbol="step", second="step", same=False, alias_words=(SUB, RET)):
    return multi_program([
        ("left.c", 0, (), 4, 0xfff1),
        (symbol, TEXT, (ADD, RET), 2, 1),
        ("right.c", 0, (), 4, 0xfff1),
        (second, TEXT if same else TEXT + 16, alias_words, 2, 1),
        ("top", TOP, (0xA9BF7BFD, 0x910003FD, bl(TOP + 8, TEXT), 0xA8C17BFD, RET), 0x12, 1),
    ])


def setUpModule():
    without_lean()


class Commands(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.folder = Path(d.name)
        self.elf = self.folder / "p"
        self.elf.write_bytes(pair())
        self.out = self.folder / "OpenDoor"

    def command(self, module, name, *args, desc=DESC, fails=None):
        argv = ["cmd", "--elf", str(self.elf), "--function", name, "--out", str(self.folder), *args]
        if module is memory:
            source = self.folder / "a.mem"
            source.write_text(desc + (" anywhere" if shifted.movable(self.elf.read_bytes()) else "") + "\n")
            argv += ["--memory", str(source)]
        buf = io.StringIO()
        with mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
            try:
                status = module.main() or 0
            except SystemExit as stop:
                status = stop.code
                print(status)
        if fails:
            self.assertTrue(status, argv)
            self.assertIn(fails, buf.getvalue(), argv)
        else:
            self.assertEqual(status, 0, buf.getvalue())
        return buf.getvalue()

    def all_three(self, name, callee=None):
        for module in (listing, paths, memory):
            argv = ["--callee", callee] if callee else []
            desc = DESC + (f" stack 16 calls {callee.split()[0]}" if callee else "")
            self.command(module, name, *argv, desc=desc)
        return json.loads((self.out / f"{name.split()[0]}.json").read_text())


class ChoiceTests(Commands):
    def test_file_address_and_body(self):
        for name, address, word in [(LEFT, TEXT, ADD), (RIGHT, TEXT + 16, SUB)]:
            report = self.all_three(name)
            self.assertEqual(report["address"], address)
            self.assertEqual(report["instructions"][0]["word"], hex(word))
        self.all_three("top", LEFT)
        self.assertIn("OpenDoor.left_step.Memory", (self.out / "top/Memory.lean").read_text())
        for module in (listing, paths, memory):
            self.command(module, "top", "--callee", RIGHT, desc=DESC + " stack 16 calls right_step", fails=LEFT.replace("left_step", "step_1"))

    def test_duplicate_and_missing(self):
        for module in (listing, paths, memory):
            for name in ("step", 'x from "step"'):
                text = self.command(module, name, fails="2 functions")
                for part in ("0x1000 (8 bytes, left.c)", "0x1010 (8 bytes, right.c)"):
                    self.assertIn(part, text)
            self.command(module, 'x from "top" in "left.c"', fails="under left.c")
            self.command(module, 'x from "step" at 0x1004', fails="does not begin")
        self.assertFalse(self.out.exists())

    def test_two_readers(self):
        data = self.elf.read_bytes()
        with mock.patch.object(shifted.File, "symbols", shifted.File(pair("other", "step")).symbols):
            self.command(listing, LEFT, fails="chose different functions")
        with mock.patch.object(shifted.File, "resolve", return_value=(TEXT + 16, 8, 1)):
            for module in (listing, paths, memory):
                self.command(module, LEFT, fails="chose different functions")
        self.assertEqual(data, self.elf.read_bytes())
        self.assertFalse(self.out.exists())

    def test_dynamic_only_and_copy(self):
        self.elf.write_bytes(shared(names=b"\0a.part.3\0"))
        self.assertEqual(self.all_three('part3 from "a.part.3"')["address"], TEXT)
        self.command(listing, 'p from "a.part.3" in "a.c"', fails="under a.c")

    def test_two_names_one_address(self):
        self.elf.write_bytes(pair("z", "a.alias", True, (ADD, RET)))
        for name in ("z", 'other from "a.alias"'):
            self.all_three(name)
            self.all_three("top", name)
            self.assertIn(f"OpenDoor.{name.split()[0]}.Memory", (self.out / "top/Memory.lean").read_text())
        self.command(paths, "top", "--callee", "z", "--callee", 'x from "a.alias"', fails="same function")

    def test_two_sizes(self):
        for data in (pair("small", "large", True, (ADD, ADD, RET)), self.fixed_alias(12)):
            self.elf.write_bytes(data)
            for module in (listing, paths, memory):
                for name in ("small", 'x from "large"', "top"):
                    said = self.command(module, name, fails="8 bytes")
                    self.assertIn("12 bytes", said)
        self.assertFalse(self.out.exists())

    def checked(self, *options, answer=None):
        """(the exit code, what check says or why it stops, what the judge is given each time: name, address, words). `answer`: Lean is played, and the judge says this. Without it Lean must not start."""
        out = io.StringIO()
        with mock.patch.object(sys, "argv", ["check", "--elf", str(self.elf), "--dir", str(self.folder), "--lean", "lean", *options]), contextlib.redirect_stdout(out), \
                mock.patch.object(check, "run", side_effect=compiler(answer) if answer else None) as run, mock.patch.object(joint, "opened", return_value={"anywhere", "fixed", "code", "reaches"}), \
                mock.patch.object(check, "judge", wraps=check.judge) as judge:
            try:
                code, said = check.main(), out.getvalue()
            except SystemExit as stop:
                code, said = 1, str(stop.code)
        if not answer:
            run.assert_not_called()
        return code, said, [c.args[2:5] for c in judge.call_args_list]

    def files(self, choice, *more):
        self.command(listing, choice, *more)
        folder = self.out / choice.split()[0]
        folder.mkdir(exist_ok=True)
        for part in check.PARTS:
            (folder / f"{part}.lean").write_text("-- nothing\n")

    def test_check_says_which_function_was_chosen(self):
        """In a file that is loaded at any address, too. The judge gets the place and the words of the chosen one, and the answer names it as the program does."""
        def answer(name):
            return ANSWER | {"example_name": f"OpenDoor.{name}.Example.runs", "variables": [], "joint": FOUND | {"rooms": []}}
        for choice, at, file, words in ((LEFT, TEXT, "left.c", (ADD, RET)), (RIGHT, TEXT + 16, "right.c", (SUB, RET))):
            own = choice.split()[0]
            self.files(choice)
            code, said, judge = self.checked("--function", choice, "--joint", answer=answer(own))
            self.assertEqual((code, [(n, a, tuple(w)) for n, a, w in judge]), (0, [(own, at, words)]), said)
            self.assertIn(f'{own} is the function "step" at {at:#x}, 8 bytes. The symbol table lists it under {file}.', said)
            self.assertIn(f"  {own} at {at:#x} in the file", said)
            self.assertIn('if another file takes over the name "step", a call', said)
        self.files("top", "--callee", LEFT)
        code, said, _ = self.checked("--function", "top", "--callee", LEFT, "--joint", answer=answer("top"))
        self.assertEqual(code, 0, said)
        self.assertEqual([said.count(x) for x in ('left_step is the function "step"', "top is the function", "takes over the name top,")], [1, 0, 1])
        self.elf.write_bytes(program({"x.isra.5": (ADD, RET)}))
        choice = 'mine from "x.isra.5"'
        self.files(choice)
        code, said, judge = self.checked("--function", choice, "--joint", answer=answer("mine"))
        self.assertEqual((code, [(n, a) for n, a, _ in judge]), (0, [("mine", PC)]), said)
        self.assertIn(f'mine is the function "x.isra.5" at {PC:#x}, 8 bytes. No source file is listed.', said)
        self.assertIn("looks like a copy that the compiler made from `x`", said)

    def test_an_own_name_that_another_function_has(self):
        """That is allowed, and the answer says which one was compared, directly behind the list of the compared functions."""
        self.elf.write_bytes(pair("left", "right"))
        choice = 'right from "left"'
        self.files(choice)
        code, said, judge = self.checked("--function", choice, "--joint", answer=ANSWER | {"example_name": "OpenDoor.right.Example.runs", "variables": [], "joint": FOUND | {"rooms": []}})
        self.assertEqual((code, judge), (0, [("right", TEXT, [ADD, RET])]), said)
        self.assertIn(f'The kernel has compared the code of these functions with it:\n  right at {TEXT:#x} in the file, base + {TEXT:#x} in memory, 2 instructions\n'
                      f'right is the function "left" at {TEXT:#x}, 8 bytes.', said)
        self.assertIn("is not what `listing` writes for this program file", self.checked("--function", "right", "--joint")[1])

    def test_an_own_name_like_a_function_of_the_library(self):
        """The call of the library's strlen stays a call that nobody has given."""
        self.elf.write_bytes(joint_files.file())
        chosen = 'strlen from "g"'
        for more in ((), ("--joint",)):
            self.assertIn("add --library strlen", self.checked("--function", "f", "--callee", chosen, "--variable", "count", *more)[1])

    def test_check_refuses_another_choice(self):
        """The files are those of the left one."""
        self.files(LEFT)
        self.files("top", "--callee", LEFT)
        mine = LEFT.split()[0]
        for more in ((), ("--joint",)):
            for choice, why in ((f'{mine} from "step" in "right.c"', "is not what `listing` writes for this program file"), (f'{mine} from "step" at 0x1010', "is not what `listing` writes for this program file"),
                                (f'{mine} from "step"', 'The program has 2 functions "step"'), (f'{mine} from "step" in "top.c"', 'lists no function "step" under top.c'),
                                (f'{mine} from "step.cold"', "cannot be proved by itself"), ('step', 'The program has 2 functions "step"')):
                code, said, _ = self.checked("--function", choice, *more)
                self.assertEqual(code, 1)
                self.assertIn(why, said, (choice, more))
            for callee in (RIGHT, f'{mine} from "step" in "right.c"'):         # top calls the left one.
                self.assertIn(naming.option("--callee", naming.Named("step_1", "step", "left.c")), self.checked("--function", "top", "--callee", callee, *more)[1])
            with mock.patch.object(shifted.File, "resolve", return_value=(TEXT + 16, 8, 1)):
                self.assertIn("Two parts of this tool chose different functions", self.checked("--function", LEFT, *more)[1])

    def test_check_does_not_take_these_yet(self):
        self.assertIn("a name with `from` for --assumed in a file that is loaded at any address yet. Nothing was checked", self.checked("--function", "top", "--assumed", LEFT)[1])
        self.assertIn('The program has 2 functions "step" at', self.checked("--function", "top", "--assumed", LEFT, "--joint")[1])      # The joint claim takes such a name, but it must say which one.
        stripped = bytearray(program({"f": (ADD, RET)}))
        stripped[PAGE + 8 + 24:PAGE + 8 + 48] = bytes(24)                  # The symbol of f.
        for data, at, why in ((pair(), TEXT, "has a name in the file, step. Give that name"), (program({"f": (ADD, RET)}), PC, "has a name in the file, f. Give that name"),
                              (multi_program([], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET))]), TEXT, None), (stripped, PC, None)):
            self.elf.write_bytes(data)
            choice = f"x at {at:#x} to {at + 8:#x}"
            for more in ((), ("--joint",)):
                if why or not more:
                    self.assertIn(why or "check supports a range of addresses only with --joint", self.checked("--function", choice, *more)[1])
            if not why:
                self.assertEqual(self.checked("--function", f"y at {at + 4:#x} to {at + 8:#x}", "--assumed", f"x at {at:#x} to {at + 4:#x}", "--joint")[0], 1)

    def test_a_range_with_the_joint_claim(self):
        """The judge gets the place and the words. The answer says that a person chose both ends, and speaks of no name that another file could take over."""
        stripped = bytearray(program({"f": (ADD, RET)}))
        stripped[PAGE + 8 + 24:PAGE + 8 + 48] = bytes(24)                  # The symbol of f.
        moved = multi_program([], extra_chunks=[(TEXT, struct.pack("<2I", ADD, RET)), (TEXT + 16, struct.pack("<3I", 0x94000000 | -4 & 0x3ffffff, ADD, RET))])
        for data, at in ((moved, TEXT), (stripped, PC)):
            self.elf.write_bytes(data)
            choice = f"x at {at:#x} to {at + 8:#x}"
            self.files(choice)
            code, said, judge = self.checked("--function", choice, "--joint", answer=ANSWER | {"example_name": "OpenDoor.x.Example.runs", "variables": [], "joint": FOUND | {"rooms": []}})
            self.assertEqual((code, judge), (0, [("x", at, [ADD, RET])]), said)
            self.assertIn(f"A person chose the range for x from {at:#x} up to but not including {at + 8:#x} (8 bytes)", said)
            self.assertNotIn("takes over the name", said)
            self.assertEqual("If Linux starts another loader, or if the loader takes another library of the same name, a call can run other code" in said, data is moved)
        self.elf.write_bytes(moved)
        top, callee = f"top at {TEXT + 16:#x} to {TEXT + 28:#x}", f"x at {TEXT:#x} to {TEXT + 8:#x}"
        self.files(callee)
        self.files(top, "--callee", callee)
        code, said, _ = self.checked("--function", top, "--callee", callee, "--joint", answer=ANSWER | {"example_name": "OpenDoor.top.Example.runs", "variables": [], "joint": FOUND | {"rooms": []}})
        self.assertEqual((code, said.count("A person chose the range for")), (0, 2), said)

    def test_a_second_name_without_a_size(self):
        """Functions written in assembler often have one. It says nothing about the size, so it is no contradiction."""
        for data in (pair("small", "bare", True, ()), self.fixed_alias(0)):
            self.elf.write_bytes(data)
            self.all_three("small")
            for module in (listing, paths):
                self.command(module, "top", "--callee", "small")
            bare = "bare" if shifted.movable(data) else "large"
            for module in (listing, paths, memory):
                self.command(module, bare, fails="ERROR")       # It has no code, so nothing can be proved about it.

    def test_a_listing_leaves_calls_of_other_libraries_out(self):
        """`listing` has no --library, so --callee must not lead to a message that asks for one."""
        fixed = libraries.program((bl(TEXT, libraries.STUB), bl(TEXT + 4, TEXT + 0x200), RET))
        for data, other, more in ((fixed, "puts", ()), (joint_files.file(), "strlen", ("--variable", "count"))):
            self.elf.write_bytes(data)
            self.command(listing, "f", "--callee", "g", *more)
            self.command(paths, "f", "--callee", "g", *more, fails=other)
            self.command(listing, "f", "--callee", "h", *more, fails="ERROR")

    @staticmethod
    def fixed_alias(size=8):
        data = bytearray(program({"small": (ADD, RET), "large": (ADD, RET), "top": (bl(PC + 16, PC), RET)}))
        struct.pack_into("<QQ", data, PAGE + 24 + 48 + 8, PC, size)
        return bytes(data)

    def test_fixed_alias(self):
        self.elf.write_bytes(self.fixed_alias())
        for name in ("small", "large", 'large_2 from "large"'):
            text = self.command(paths, "top", "--callee", name)
            self.assertIn(f"call at 0: bl {name.split()[0]}.", text)

    def test_quote_and_replay(self):
        for symbol in ("x.isra.5", "it's$part", "two words"):
            for data in (pair(symbol, "unused"), program({symbol: (ADD, RET), "top": (bl(PC + 8, PC), RET)})):
                self.elf.write_bytes(data)
                text = self.command(paths, "top", fails="--callee '")
                option = text.split("--callee '", 1)[1].split(" to allow")[0].split(", or ")[0].strip()
                flag, name = shlex.split("--callee '" + option)
                self.assertEqual(naming.parse(name, flag).symbol, symbol)
                self.command(paths, "top", flag, name)

    def test_bad_name(self):
        for symbol in ('a"b', "a\nb", "a»b"):
            self.elf.write_bytes(pair(symbol, "unused"))
            self.command(listing, f'x from "{symbol}"', fails="can't be read")
            text = self.command(paths, "top", fails="no usable function name")
            self.assertNotIn("--callee", text)

    def test_shadow_and_recursion(self):
        self.elf.write_bytes(pair("real", "spare"))
        self.command(paths, 'real from "top"', "--callee", 'spare from "real"')
        self.command(paths, "top", "--callee", 'real from "spare"', fails='real_1 from "real"')
        self.elf.write_bytes(multi_program([("rec", TEXT, (bl(TEXT, TEXT), RET), 2, 1)]))
        # `listing` and `paths` take it, in a file at any address as in one with fixed addresses. Only the joint claim has room for it, so the older claims refuse.
        self.assertIn("rec", self.command(listing, 'again from "rec"'))
        with self.assertRaisesRegex(ValueError, "calls itself"):
            shifted.function(self.elf.read_bytes(), "rec")
        self.elf.write_bytes(multi_program([("rec", TEXT, (0xB4000060, bl(TEXT + 4, TEXT), ADD, RET), 2, 1)]))        # cbz x0, to the ret
        text = self.command(paths, 'again from "rec"', "--cut", "1", "--cut", "2")
        self.assertIn("or a call of itself. Only the joint claim (CertifiedJoint) has room for that.", text)
        self.assertTrue(text.rstrip().endswith("--joint"), text)

    def test_file_repeated(self):
        self.elf.write_bytes(pair().replace(b"right.c\0", b"left.c\0\0"))
        self.command(paths, LEFT, fails="2 functions")
        self.command(paths, "top", "--callee", 'x from "step" at 0x1000')

    def test_memory_folder(self):
        self.command(memory, "top", "--callee", LEFT, desc=DESC + " stack 16 calls nope", fails="must occur once")
        self.assertFalse(self.out.exists())

    def test_an_own_name_with_underscore(self):
        name = '_step from "step" in "left.c"'
        self.all_three(name)
        self.all_three("top", name)
        body = (self.out / "top/Memory.lean").read_text()
        self.assertIn("(f := (OpenDoor._step.code base))", body)
        self.assertIn("MemorySignedCall.returnsTo_shift", body)

    def test_global_under_file_entry_is_not_local(self):
        self.command(listing, 'x from "top" in "right.c"', fails="under right.c")

    def test_moved_two_ambiguous_aliases(self):
        self.elf.write_bytes(multi_program([
            ("one", TEXT, (ADD, RET), 2, 1), ("two", TEXT, (ADD, RET), 2, 1),
            ("one", TEXT + 16, (SUB, RET), 2, 1), ("two", TEXT + 16, (SUB, RET), 2, 1),
            ("top", TOP, (bl(TOP, TEXT + 16), RET), 0x12, 1)]))
        text = self.command(paths, "top", fails='from "one" at 0x1010')
        self.command(paths, "top", *shlex.split(text.split("Give ")[1].split(" to allow")[0]))
        self.command(paths, "top", "--callee", 'chosen from "two" at 0x1010')
