# SPDX-License-Identifier: Apache-2.0
"""Tests of stubs.py, and of variables, links and left-out ways in files loaded at any address (without Lean). Each wrong file differs in one point from the right one."""
import contextlib
import io
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock  # noqa: F401

from . import check, constants, joint, listing, paths, shifted, stack_guard, stubs, test_shifted, test_stack_guard, variables
from .test_shifted import ADD, ALIGN, DATA, DYNAMIC, RET, SIZE, TEXT, add_imm, adrp, bl, ldr_uoff
from .test_stack_guard import FAIL_SLOT, GLOB_DAT, JUMP_SLOT, RELATIVE, SLOT

LEN_SLOT, LINK = DATA + 0x830, DATA + 0x838
LEN_STUB, F, G = TEXT + 0x740, TEXT, TEXT + 0x200
COUNT, OTHER = DATA + ALIGN, DATA + ALIGN + 8                      # Two variables in .bss, behind what the loader closes.
STR = 0xF9000000                                                   # str x0, [x0]
CBZ = lambda rt, far: 0xB4000000 | (far & (1 << 19) - 1) << 5 | rt


def stub(at, slot, last=stubs.BR_X17, bti=False, add=None):
    page = adrp(16, (slot >> 12) - (at >> 12))
    return (*((stubs.BTI_C,) if bti else ()), page, 0xF9400211 | (slot & 0xfff) // 8 << 10, 0x91000210 | (slot & 0xfff if add is None else add) << 10, last)


def to_data(at, rn=1, pc=TEXT):
    return adrp(rn, (at >> 12) - (pc >> 12))


def file(words=None, *, now=True, closed=((DATA, ALIGN),), number=3, kind=JUMP_SLOT, addend=0, symbols=None, more=(), stub_words=None, relocations=None, objects=None, tags=(), g=(ADD, RET)):
    """f calls strlen through its stub, then g, and adds to the variable `count`."""
    words = words or (bl(TEXT, LEN_STUB), bl(TEXT + 4, G), to_data(COUNT), ldr_uoff(3, 2, 1, COUNT & 0xfff), RET)
    funcs = [("f", F, words, 0x12, 1), ("g", G, g, 0x12, 1), ("strlen_stub_bytes", LEN_STUB, stub_words or stub(LEN_STUB, LEN_SLOT), 0x12, 1)]
    return test_stack_guard.guarded_program(
        funcs, relocations=((SLOT, GLOB_DAT, 1, 0), (LINK, RELATIVE, 0, COUNT)) if relocations is None else relocations,
        jmprel=((FAIL_SLOT, JUMP_SLOT, 2, 0), (LEN_SLOT, kind, number, addend), *more),
        dyn_syms=symbols or [("__stack_chk_guard", 0x11, 8), ("__stack_chk_fail", 0x12, 0), ("strlen", 0x12, 0), ("maybe", 0x22, 0)],
        loads=[(5, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, 2 * ALIGN, ALIGN)], closed=closed,
        objects=[("count", COUNT, 8), ("other", OTHER, 8)] if objects is None else objects, extra_tags=(*(((stubs.FLAGS_1, 1),) if now else ()), *tags))


HEAD, GOT = TEXT + 0x700, DATA + 0x800


def table_head(got=GOT, at=HEAD, bti=False):
    """The head of the linker's table: stp x16, x30, [sp, #-16]!; adrp x16; ldr x17, [x16, #]; add x16, x16, #; br x17."""
    room, begin = got + 16, at + 4 * bti
    pages = (room >> 12) - (begin + 4 >> 12)
    return ((0xD503245F,) if bti else ()) + (0xA9BF7BF0, 0x90000010 | (pages & 3) << 29 | (pages >> 2 & (1 << 19) - 1) << 5, 0xF9400211 | (room & 0xfff) >> 3 << 10, 0x91000210 | (room & 0xfff) << 10, stubs.BR_X17)


def late_file(words=None, *, head=None, slot=HEAD, **how):
    """As `file`, linked without -z now: before the first call the slot of strlen leads to the head of the linker's table."""
    data = bytearray(file(words, now=False, **how))
    begin, size, count = struct.unpack_from("<Q", data, 0x20)[0], *struct.unpack_from("<HH", data, 0x36)
    heads = [struct.unpack_from("<IIQQQQ", data, begin + size * i) for i in range(count)]
    for at, raw in ((HEAD, struct.pack(f"<{len(head or table_head())}I", *(head or table_head()))), (LEN_SLOT, struct.pack("<Q", slot))):
        offset, = [off + at - place for kind, _, off, place, _, room in heads if kind == 1 and place <= at and at + len(raw) <= place + room]
        data[offset:offset + len(raw)] = raw
    return bytes(data)


def setUpModule():
    """The tests here are about `listing` and `paths` with everything open. Not every version opens it: `jointOpen` in judge.lean."""
    patch = mock.patch.object(joint, "opened", return_value={"anywhere", "vars", "guard"})
    patch.start()
    unittest.addModuleCleanup(patch.stop)


class Stubs(unittest.TestCase):
    def refused(self, why, **how):
        with self.assertRaisesRegex(ValueError, why):
            stubs.at(shifted.File(file(**how)), LEN_STUB)

    def test_the_name_comes_from_the_entry_for_the_loader(self):
        found = stubs.at(shifted.File(file()), LEN_STUB)
        self.assertEqual((found.name, found.at, found.slot, found.version, found.library), ("strlen", LEN_STUB, LEN_SLOT, None, None))
        self.assertIn("doesn't say from which library", str(found))
        self.assertEqual(stubs.at(shifted.File(file(stub_words=stub(LEN_STUB, LEN_SLOT, bti=True))), LEN_STUB).name, "strlen")

    def test_a_page_is_the_same_everywhere(self):
        self.assertEqual({stubs.PAGE, stack_guard.PAGE}, {constants.PAGE})

    def test_each_way_to_bind_at_the_start_counts(self):
        for tag, value in ((stubs.BIND_NOW, 0), (stubs.FLAGS, 8), (stubs.FLAGS_1, 1)):
            self.assertTrue(stubs.at_once(shifted.File(file(now=False, tags=((tag, value),)))))
        for tag, value in ((stubs.FLAGS, 2), (stubs.FLAGS_1, 0x08000000)):
            self.assertFalse(stubs.at_once(shifted.File(file(now=False, tags=((tag, value),)))))

    def test_a_file_that_looks_for_the_function_later(self):
        self.refused(r"only when it is called for the first time.*Link the program with -z now", now=False)
        for bti in (False, True):
            found = stubs.at(shifted.File(late_file(head=table_head(bti=bti))), LEN_STUB, late=True)
            self.assertEqual((found.name, found.slot, found.late), ("strlen", LEN_SLOT, True))
        self.assertFalse(stubs.at(shifted.File(file()), LEN_STUB, late=True).late)          # With -z now nothing is late, whoever asks.
        with self.assertRaisesRegex(ValueError, "only when it is called for the first time"):          # Without the permission as before.
            stubs.at(shifted.File(late_file()), LEN_STUB)

    def test_only_the_one_way_through_the_loader(self):
        def refused(why, **how):
            with self.subTest(why), self.assertRaisesRegex(ValueError, f"{why}.*Link the program with -z now"):
                stubs.at(shifted.File(late_file(**how)), LEN_STUB, late=True)
        refused("doesn't lead to the linker's table", slot=0)
        refused("doesn't lead to the linker's table", slot=HEAD + 2)
        refused("is signed or has no address", tags=((stubs.PAC_PLT, 0),))
        refused("its entry has type", kind=GLOB_DAT)
        for i in range(5):
            words = list(table_head())
            words[i] ^= 1 << 5
            refused("has a form that this script does not know", head=tuple(words))
        refused("has a form that this script does not know", head=table_head(got=GOT + 8))

    def test_a_slot_that_stays_open(self):
        self.refused("can still be written when the program runs", closed=())
        self.refused("can still be written when the program runs", closed=((DATA, 0xffff),))       # The loader rounds the end down to a page.

    def test_the_form_of_the_stub(self):
        for words in (stub(LEN_STUB, LEN_SLOT, last=0xD61F0200), stub(LEN_STUB, LEN_SLOT, last=0xD63F0220), stub(LEN_STUB, LEN_SLOT, add=8), (ADD, *stub(LEN_STUB, LEN_SLOT)[1:])):
            self.refused("a form that this script does not know", stub_words=words)

    def test_the_entry_for_the_loader(self):
        self.refused("doesn't simply name a function", addend=8)
        self.refused("doesn't simply name a function", kind=257)
        self.refused("doesn't simply name a function", number=0)
        self.refused("another one overlaps it", more=((LEN_SLOT, JUMP_SLOT, 2, 0),))
        self.refused("another one overlaps it", more=((LEN_SLOT + 4, 257, 2, 0),))
        self.refused("a weak symbol", number=4)

    def test_a_function_of_the_file_itself(self):
        data = bytearray(file())
        struct.pack_into("<H", data, 0x200 + 24 * 3 + 6, 1)         # strlen now has a section in this file.
        with self.assertRaisesRegex(ValueError, "which this file defines itself, but another file may take over that name"):
            stubs.at(shifted.File(bytes(data)), LEN_STUB)


class Functions(unittest.TestCase):
    RANGES = ((COUNT, 8),)

    def read(self, data=None, callees=("g",), ranges=RANGES, library=("strlen",), **how):
        return shifted.File(data or file()).function("f", callees, ranges, library, **how)

    def refused(self, why, *args, **how):
        with self.assertRaisesRegex(ValueError, why):
            self.read(*args, **how)

    def test_a_stub_a_call_and_a_variable_in_one_function(self):
        self.assertEqual(self.read()[0], F)
        self.assertEqual(self.read(callees=None, library=None)[0], F)              # As `listing` asks.

    def test_a_tail_call_through_a_stub(self):
        jump = lambda at, to: bl(at, to) & 0x7fffffff
        data = file((ADD, jump(TEXT + 4, LEN_STUB)))
        self.assertEqual(self.read(data)[0], F)
        self.refused(r"a plain branch \(a tail call\) to strlen .*which was not given with --library", data, library=("memcpy",))
        self.refused(r"a plain branch \(a tail call\) to a stub for another library", data, library=())
        data = file((ADD, jump(TEXT + 4, G)))
        self.assertEqual(self.read(data, never=("g",), callees=())[0], F)          # Left out, as a call is.

    def test_each_of_them_must_be_given(self):
        self.refused("strlen .*which was not given with --library", library=("memcpy",))
        self.refused(r"stub for another library \(@plt\)", library=())             # As `check` asks today.
        self.refused("which was not given with --callee", callees=("h",))
        self.refused(r"\(ADRP \+ load\) reads 8 bytes", ranges=((OTHER, 8),))
        self.refused("takes an address in the program file", ranges=())

    def test_a_link(self):
        words = (to_data(LINK), ldr_uoff(3, 1, 1, LINK & 0xfff), ldr_uoff(3, 0, 1, 0), RET)
        links = {}
        self.read(file(words), callees=(), library=(), links=links)
        self.assertEqual(links, {LINK: COUNT})
        self.refused("accesses a relocation of type 1027", file(words), callees=(), library=())       # As `check` asks today.
        self.refused("loads the address", file(words), callees=(), library=(), ranges=((OTHER, 8),), links={})
        self.refused("can still be written", file(words, closed=((DATA, 0x800),)), callees=(), library=(), links={})
        half = (to_data(LINK), ldr_uoff(2, 1, 1, LINK & 0xfff), RET)
        self.refused("loads 4 bytes at", file(half), callees=(), library=(), links={})
        self.refused("accesses the relocation at .* which is for strlen", file(words, relocations=((SLOT, GLOB_DAT, 1, 0), (LINK, GLOB_DAT, 3, 0))), callees=(), library=(), links={})

    def test_code_that_leads_only_to_a_call_that_is_left_out(self):
        end = (to_data(OTHER, 0), add_imm(0, 0, OTHER & 0xfff), bl(TEXT + 0x10, G), RET)
        self.read(file((CBZ(0, 2), RET, *end)), callees=(), library=(), ranges=(), never=("g",))
        self.refused("takes an address in the program file", file((CBZ(0, 2), RET, *end)), callees=("g",), library=(), ranges=())
        # One way from the ADRP comes back: then the address must be given.
        self.refused("takes an address in the program file", file((CBZ(0, 2), RET, end[0], CBZ(1, -2), bl(TEXT + 0x10, G), RET)), callees=(), library=(), ranges=(), never=("g",))

    def test_left_out(self):
        self.assertEqual(shifted.left_out([CBZ(0, 2), RET, ADD, ADD, bl(16, 0)], {4}), {2, 3, 4})
        self.assertEqual(shifted.left_out([CBZ(0, 2), ADD, ADD, bl(12, 0)], {3}), {0, 1, 2, 3})
        self.assertEqual(shifted.left_out([0x14000000, bl(4, 0)], {1}), {1})        # A loop without an end never comes to the call.
        self.assertEqual(shifted.left_out([0x54000040, RET, ADD, bl(12, 0)], {3}), {2, 3})
        self.assertEqual(shifted.left_out([0x36000040, RET, ADD, bl(12, 0)], {3}), {2, 3})
        self.assertEqual(shifted.left_out([ADD, 0xD61F0000, bl(8, 0)], {2}), {2})   # BR leaves the function.


class Variables(unittest.TestCase):
    def test_places_are_distances_and_the_rules_stay(self):
        (one,), codes = variables.read(file(), [("count", True, None)], [("f", F, 5)]), None
        self.assertEqual((one.at, one.size, one.section, one.can_write), (COUNT, 8, ".bss", True))
        with self.assertRaisesRegex(ValueError, "RELRO"):
            variables.read(file(closed=((DATA, ALIGN + 1),)), [("count", True, None)])
        with self.assertRaisesRegex(ValueError, "no symbol named"):
            variables.read(file(), [("none", None, None)])

    def test_a_copy_of_a_variable_of_another_library(self):
        copied = file(relocations=((SLOT, GLOB_DAT, 1, 0), (COUNT, stack_guard.COPY, 1, 0)))
        with self.assertRaisesRegex(ValueError, "a variable of another library"):
            variables.read(copied, [("count", None, None)])
        self.assertEqual(variables.read(copied, [("other", None, None)])[0].at, OTHER)


class Commands(unittest.TestCase):
    def go(self, command, *more, data=None):
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder, "p.elf")
            elf.write_bytes(data or file())
            out = io.StringIO()
            with contextlib.redirect_stdout(out), contextlib.redirect_stderr(out), unittest.mock.patch("sys.argv", ["x", "--elf", str(elf), "--function", "f", "--out", folder, *more]):
                try:
                    command()
                except SystemExit as stop:
                    print(stop.code or "", file=out)
        return out.getvalue()

    def test_paths_over_a_stub_and_a_call(self):
        said = self.go(paths.main, "--library", "strlen", "--callee", "g", "--variable", "count")
        self.assertTrue(said.rstrip().endswith(" --callee g --library strlen --variable count --joint"), said[-400:])
        self.assertNotIn("the nine claims", said)
        self.assertIn(f"call at 0: bl strlen (the file doesn't say from which library), through the stub at {LEN_STUB:#x}, which reads its address from {LEN_SLOT:#x}", said)
        self.assertIn("call at 1: bl g. Not in the file: prove this step from the claim of g", said)

    def test_a_function_of_the_file_that_the_statement_describes(self):
        def asked(*options, opened=frozenset({"anywhere", "vars", "guard", "assumed.described"})):
            with tempfile.TemporaryDirectory() as folder, mock.patch.object(joint, "opened", return_value=opened), contextlib.redirect_stdout(io.StringIO()) as out:
                (Path(folder) / "p.so").write_bytes(file())
                with mock.patch.object(sys, "argv", ["paths", "--elf", str(Path(folder) / "p.so"), "--function", "f", "--library", "strlen", "--variable", "count", "--out", folder, *options]):
                    try:
                        paths.main()
                    except SystemExit as stop:
                        return str(stop)
                self.assertTrue((Path(folder) / "OpenDoor/f/Paths.lean").is_file())
                return out.getvalue()
        said = asked("--assumed", "g")
        for words in ("path0: from 2 to return at 4", "call at 0: bl strlen", f"call at 1: bl g, at {G:#x} in the file. What it does is only assumed: the statement must describe it",
                      "The next way starts at 2", "--library strlen --variable count --assumed g --joint", "Give `check` the same options and --joint."):
            self.assertIn(words, said)
        with mock.patch.object(listing, "describe", side_effect=lambda *a, real=listing.describe, **k: (lambda r, t: ({**r, "calls": [{**c, "names": [*c["names"], "___errno_location"] if "g" in c["names"] else c["names"]} for c in r["calls"]]}, t))(*real(*a, **k))):
            self.assertIn(f"--assumed g: at {G:#x} stands __errno_location. Give --library __errno_location", asked("--assumed", "g"))
        self.assertIn("g is given with --assumed and once more", asked("--assumed", "g", "--callee", "g"))
        self.assertIn("--assumed exit: it does not come back", asked("--assumed", "exit"))
        self.assertIn("--assumed: this check does not support that claim yet", asked("--assumed", "g", opened={"anywhere", "vars", "guard"}))

    def test_what_is_missing_or_too_much_is_named(self):
        self.assertIn("add --library strlen", self.go(paths.main, "--callee", "g", "--variable", "count"))
        self.assertIn("--library memcpy: no call of it through a stub", self.go(paths.main, "--library", "strlen", "--library", "memcpy", "--callee", "g", "--variable", "count"))
        self.assertIn("--library g: no call of it through a stub", self.go(paths.main, "--library", "strlen", "--library", "g", "--variable", "count"))
        self.assertIn("strlen is given with --library and with --callee or --never", self.go(paths.main, "--library", "strlen", "--never", "strlen"))
        self.assertIn("-z now", self.go(paths.main, "--library", "strlen", "--callee", "g", "--variable", "count", data=file(now=False)))

    def test_what_this_version_does_not_support(self):
        """Then there is no listing and there are no steps either: nobody could check a proof about them."""
        fixed = bytearray(file())
        struct.pack_into("<H", fixed, 16, 2)
        with unittest.mock.patch.object(joint, "opened", return_value={"fixed"}), unittest.mock.patch.object(check, "claims_open", return_value=set()):
            for command in (listing.main, paths.main):
                for data in (file(), bytes(fixed)):
                    self.assertEqual(self.go(command, "--variable", "count", data=data), "ERROR: --variable: this check does not support that claim yet\n")
                self.assertIn("ERROR: --never is not supported yet for a file that is loaded at any address: this check does not support that claim yet", self.go(command, "--never", stack_guard.FAIL))
            self.assertIn("ERROR: --library is not supported yet for a file that is loaded at any address: this check does not support that claim yet", self.go(paths.main, "--library", "strlen"))
            argv = ["check", "--elf", "", "--function", "f", "--dir", "", "--variable", "count"]
            with tempfile.TemporaryDirectory() as folder:
                argv[2], argv[6] = str(Path(folder, "p.elf")), folder
                Path(argv[2]).write_bytes(bytes(fixed))
                with unittest.mock.patch("sys.argv", argv), self.assertRaisesRegex(SystemExit, "^ERROR: --variable: this check does not support that claim yet$"):
                    check.main()

    def test_the_new_options_are_for_moved_files(self):
        fixed = bytearray(file())
        struct.pack_into("<H", fixed, 16, 2)
        for more in (("--library", "strlen"), ("--variable", "count")):
            self.assertIn("only for a file that is loaded at any address", self.go(paths.main, *more, data=bytes(fixed)))
        for more in (("--never", "g"), ("--variable", "count")):
            self.assertIn("only for a file that is loaded at any address", self.go(listing.main, *more, data=bytes(fixed)))


if __name__ == "__main__":
    unittest.main()
