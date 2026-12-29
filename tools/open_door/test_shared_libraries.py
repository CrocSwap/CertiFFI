# SPDX-License-Identifier: Apache-2.0
"""Tests for programs with fixed addresses that use shared libraries (without Lean). Each wrong file differs in one point from one that is accepted."""
import contextlib
import io
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from tools.walk_gen.safety import linked

from . import check, constants, listing, paths, shifted, stubs
from .test_shifted import ADD, ALIGN, DATA, DYNAMIC, FREE, GOT, RET, SIZE, TABLES, TEXT, bl

GLOB_DAT, JUMP_SLOT, SLOT, STUB, CHOOSER = 1025, 1026, GOT + 0x18, TEXT + 0x700, TEXT + 0x600
NAMES = b"\0puts\0"
ADRP = 0x90000010 | ((SLOT >> 12) - (STUB >> 12) & 3) << 29 | ((SLOT >> 12) - (STUB >> 12) >> 2 & (1 << 19) - 1) << 5
STUB_WORDS = (ADRP, 0xF9400211 | (SLOT & 0xfff) // 8 << 10, 0x91000210 | (SLOT & 0xfff) << 10, 0xD61F0220)


def program(words=(ADD, RET), *, kind=2, relocations=((FREE, GLOB_DAT, 1, 0),), closed=(), table_mark=2, loader=True, more=(), undefined=(), ifunc=None):
    """`f` and `g` in a program for fixed addresses, with a table for the loader and a stub for `puts`. With `ifunc` a static one: the stub is for the IFUNC of this name."""
    loader = loader and not ifunc
    functions = [("f", TEXT, words), ("g", TEXT + 0x200, (ADD, RET)), *more]
    names, symbols = b"\0" + b"".join(name.encode() + b"\0" for name in [*(name for name, *_ in functions), *([ifunc] if ifunc else [])]), bytes(24)
    for name, at, ws in functions:
        label = names.find(b"\0" + name.encode() + b"\0") + 1
        symbols += struct.pack("<IBBHQQ", label, 0x12, 0, int(name not in undefined), at, 4 * len(ws))
    if ifunc:
        symbols += struct.pack("<IBBHQQ", names.rfind(b"\0" + ifunc.encode() + b"\0") + 1, 0x1a, 0, 1, CHOOSER, 8)
    rela = b"".join(struct.pack("<QQq", at, sym << 32 | what, add) for at, what, sym, add in relocations)
    slots = struct.pack("<QQq", SLOT, 1032, CHOOSER) if ifunc else struct.pack("<QQq", SLOT, 1 << 32 | JUMP_SLOT, 0)
    dynsym = bytes(24) + struct.pack("<IBBHQQ", 1, 0x12, 0, 0, 0, 0)
    tags = {7: TABLES, 8: len(rela), 9: 24, 23: TABLES + len(rela), 2: 24, 20: 7, 6: 0x200, 5: 0x300, 10: len(NAMES), 11: 24, 3: GOT}
    dynamic = b"".join(struct.pack("<QQ", *x) for x in tags.items()) + bytes(16)
    heads = [struct.pack("<IIQQQQQQ", 1, 5, 0, 0, 0, 0x2000, 0x2000, ALIGN), struct.pack("<IIQQQQQQ", 1, 6, ALIGN, DATA, DATA, SIZE, SIZE, ALIGN)]
    heads += [struct.pack("<IIQQQQQQ", 2, 6, ALIGN, DYNAMIC, DYNAMIC, len(dynamic), len(dynamic), 8)] if loader else []
    heads += [struct.pack("<IIQQQQQQ", shifted.RELRO, 4, at, at, at, n, n, 1) for at, n in closed]
    data = bytearray(ALIGN + SIZE)
    for at, raw in ((64, b"".join(heads)), (0x200, dynsym), (0x300, NAMES), (TABLES, rela + slots), (0xa00, symbols), (0xb80, names), (ALIGN, dynamic),
                    *((at, struct.pack(f"<{len(ws)}I", *ws)) for _, at, ws in functions), (STUB, struct.pack("<4I", *STUB_WORDS))):
        data[at:at + len(raw)] = raw
    sections = [(0,) * 10, (0, 1, 6, TEXT, TEXT, 0x800, 0, 0, 4, 0), (0, 2, 0, 0, 0xa00, len(symbols), 3, 1, 8, 24), (0, 3, 0, 0, 0xb80, len(names), 0, 0, 1, 0),
                (0, 4, table_mark, TABLES, TABLES, len(rela) + 24, 0, 2 if ifunc else 0, 8, 24)]
    data[:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, 183, 1, 0, 64, len(data), 0, 64, 56, len(heads), 64, len(sections), 3)
    return bytes(data) + b"".join(struct.pack("<IIQQQQIIQQ", *s) for s in sections)


def heads(kind, *segments, marks=None):
    """The first bytes of a file with these segments (kind, bytes, alignment). `marks`: DT_FLAGS_1 in its table for the loader, if it has one."""
    segments = [*segments, *([] if marks is None else [(2, struct.pack("<QQQQ", 0x6ffffffb, marks, 0, 0), 8)])]
    data, at = b"", 64 + 56 * len(segments)
    table = b""
    for what, raw, align in segments:
        table += struct.pack("<IIQQQQQQ", what, 4, at + len(data), 0, 0, len(raw), len(raw), align)
        data += raw
    return b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, 183, 1, 0, 64, 0, 0, 64, 56, len(segments), 64, 0, 0) + table + data


class WordsOfTheAnswer(unittest.TestCase):
    """What `check` says about other code in the same process, and about guarded pages."""
    LOADER = 3, b"/lib/ld-linux-aarch64.so.1\0", 1
    MARK = 0x6474e553, struct.pack("<III4sIII", 4, 16, 5, b"GNU\0", 0xc0000000, 4, 1) + bytes(4), 8
    ALL = ("Not covered: a process in which other code makes the pages of this function writable and changes them. "
           "Start functions of the program and its libraries, files from LD_PRELOAD or LD_AUDIT, and a debugger could do that.")
    STATIC = "Not covered: a process in which other code makes the pages of this function writable and changes them. Start functions of the program and a debugger could do that."

    def test_other_code_in_the_process(self):
        for name, data, words in (("fixed, with a loader", heads(2, self.LOADER, marks=0), self.ALL), ("any address, with a loader", heads(3, self.LOADER, marks=0x8000001), self.ALL),
                                  ("a shared library", heads(3, marks=1), self.ALL), ("a table for the loader, no mark: not sure", heads(2, marks=0), self.ALL),
                                  ("static", heads(2), self.STATIC), ("static, any address", heads(3, marks=0x8000001), self.STATIC)):
            with self.subTest(name):
                self.assertEqual(check.not_covered(data), words)

    def test_guarded_pages(self):
        for name, data, words in (("static", heads(2, self.MARK), "for example the comparison for qsort."), ("fixed, with a loader", heads(2, self.LOADER, self.MARK, marks=0), "for example the comparison for qsort."),
                                  ("a shared library", heads(3, self.MARK, marks=1), "That is how other files usually call a function of a shared library.")):
            with self.subTest(name):
                line, = check.landing_lines(data)
                self.assertTrue(line.startswith("WHICH CALLS THIS COVERS: only a direct call (BL). This file is built for BTI") and line.endswith(words), line)
        for data in (heads(2), heads(3, marks=1), heads(2, self.LOADER, marks=0)):
            self.assertEqual(check.landing_lines(data), [])


class SharedLibraries(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.dir = Path(folder.name)

    def elf(self, **how):
        path = self.dir / "p.elf"
        path.write_bytes(program(**how))
        return path

    def refused(self, why, **how):
        elf = self.elf(**how)
        with self.assertRaisesRegex(ValueError, why):
            listing.read(elf, "f")

    def test_both_readers_take_the_function(self):
        elf = self.elf()
        self.assertTrue(constants.with_loader(elf.read_bytes()))
        self.assertEqual(listing.read(elf, "f")[1:3], (TEXT, (ADD, RET)))
        self.assertEqual(check.function(elf.read_bytes(), "f"), (TEXT, [ADD, RET]))
        paths.write(elf, "f", [], self.dir)
        self.assertTrue((self.dir / "OpenDoor/f/Paths.lean").is_file())

    def test_a_name_in_the_symbol_table_does_not_make_a_stub_the_function(self):
        """Without -pie the linker can give a function of another library the address of its stub in the table of symbols. Then the stub looks like the function."""
        call = (bl(TEXT, STUB), RET)
        wanted = {"--callee": "a call of puts, a function of another library|the file has no function|has no function named", "--library": "the program file shows no call of memcpy|--library puts: the library has contracts|calls the stub of puts, a function",
                  "--assumed": "it takes the address of something in the program file|a call of puts, a function of another library|has no function named|has no function (puts|memcpy)"}
        for name, undefined in (("puts", ()), ("memcpy", ()), ("puts", ("puts",)), ("memcpy", ("memcpy",))):        # The linker writes such a name without a section.
            elf = self.elf(words=call, more=[(name, STUB, STUB_WORDS)], undefined=undefined)
            for option in wanted:
                with self.subTest(name=name, option=option, undefined=undefined):
                    argv = ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir), "--lean", "lean", option, name]
                    with mock.patch.object(check, "run") as run, mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()), self.assertRaises(SystemExit) as stop:
                        check.main()
                    self.assertRegex(str(stop.exception), wanted[option])
                    run.assert_not_called()

    def test_the_name_of_a_stub_in_a_static_program(self):
        call = (bl(TEXT, STUB), RET)
        for more in ([], [("memcmp", STUB, STUB_WORDS)], [("memcpy", STUB, STUB_WORDS)]):
            elf = self.elf(words=call, ifunc="memcpy", more=more)
            with self.subTest(more=more):
                self.assertEqual(check.library_calls(elf, "f", ["memcpy"]), {"memcpy": ("memcpy", STUB, "the linker's stub of an IFUNC with this name: the program picks the code when it starts", [0])})
                with self.assertRaisesRegex(SystemExit, "--library memcmp: the program file shows no call of memcmp in f"):
                    check.library_calls(elf, "f", ["memcmp"])

    def test_the_tool_for_certificates_still_refuses(self):
        for more in ({}, dict(by_hand=True)):
            with self.assertRaisesRegex(ValueError, "expected static ELF without runtime relocation"):
                linked.load_image(self.elf(), ["f"], **more)

    def test_a_relocation_in_the_code(self):
        self.refused("which is code or not in a segment that can be written", relocations=((TEXT, GLOB_DAT, 1, 0),))
        with self.assertRaisesRegex(SystemExit, "which is code or not in a segment that can be written"):
            check.function(program(relocations=((TEXT, GLOB_DAT, 1, 0),)), "f")

    def test_a_relocation_of_an_unknown_type(self):
        self.refused("a relocation has the type 999", relocations=((FREE, 999, 1, 0),))

    def test_a_range_that_the_loader_closes_over_the_code(self):
        self.refused("makes the pages of f read-only", closed=((TEXT, 0x100),))
        self.assertEqual(listing.read(self.elf(closed=((DATA, 0x800),)), "f")[1], TEXT)

    def test_a_table_that_is_not_for_the_loader_stays_refused(self):
        self.refused("unresolved text relocation", table_mark=0)
        self.refused("unresolved text relocation", loader=False)            # A static program: no loader has read the table.

    def test_the_name_behind_a_stub(self):
        elf = self.elf(words=(bl(TEXT, STUB), bl(TEXT + 4, TEXT + 0x200), RET))
        self.assertEqual(stubs.name(constants.Fixed(elf.read_bytes()), STUB), "puts")
        self.assertIsNone(stubs.name(constants.Fixed(elf.read_bytes()), TEXT))
        report, _ = listing.describe(elf, "f")
        self.assertEqual([(c["index"], c["names"]) for c in report["calls"]], [(0, ["puts"]), (1, ["g"])])

    def test_a_call_of_another_library_is_no_callee(self):
        elf = self.elf(words=(0xB4000040, bl(TEXT + 4, STUB), RET))         # cbz x0 around the call
        with self.assertRaisesRegex(SystemExit, r"a call of puts, a function of another library\. .* Give --never puts"):
            paths.reached(elf, "f", ["puts"])
        self.assertEqual(paths.reached(elf, "f", [], ["puts"])[2], {("f", 1): ("puts", STUB)})
        lines, _ = paths.write(elf, "f", [], self.dir, never=["puts"])
        self.assertIn("comes to the call of puts at instruction 1", lines[0])

    def test_library_does_not_take_a_stub(self):
        elf = self.elf(words=(bl(TEXT, STUB), RET))
        with mock.patch.object(check, "CONTRACTS", {**dict.fromkeys(check.CONTRACTS), "puts": None} if isinstance(check.CONTRACTS, dict) else (*check.CONTRACTS, "puts")), \
                self.assertRaisesRegex(SystemExit, "puts"):
            check.library_calls(elf, "f", ["puts"])

    def test_the_answer_says_what_is_trusted(self):
        line, = check.loader_lines(program(), "f")
        self.assertIn("TRUSTED FOR THIS, not proved: the loader leaves this program at its addresses.", line)
        self.assertEqual(check.loader_lines(program(kind=3), "f"), [])
        self.assertEqual(check.loader_lines(program(loader=False), "f"), [])

    def test_the_command_says_so_too(self):
        elf, out = self.elf(relocations=((TEXT, GLOB_DAT, 1, 0),)), io.StringIO()
        with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", str(self.dir)]), contextlib.redirect_stdout(out), \
                self.assertRaisesRegex(SystemExit, "This check must be sure what the loader writes into this program"):
            check.main()


class PageOfAStub(unittest.TestCase):
    """A later segment replaces each page that it touches, also if it is empty in the file. Then the stub is gone, though its bytes stand in the file."""

    def with_segment(self, data, at, size=8):
        """The file with a load segment of `size` bytes in memory and none in the file, in place of the mark for RELRO."""
        data, count = bytearray(data), struct.unpack_from("<H", data, 56)[0]
        old = [bytes(data[64 + 56 * i:120 + 56 * i]) for i in range(count)]
        rest = [h for h in old[1:] if h[:4] != struct.pack("<I", shifted.RELRO)]                       # The mark for RELRO makes room behind the code: load segments stand in order.
        data[64:64 + 56 * count] = b"".join([old[0], struct.pack("<IIQQQQQQ", 1, 6, at % ALIGN, at, at, 0, size, ALIGN), *rest])
        return bytes(data)

    def test_the_stub_of_a_static_program(self):
        data = program(ifunc="memcpy", closed=((DATA, 8),))
        def test(data, stub=True):
            sections, segments = listing.tables(data)
            listing.in_memory(data, sections, segments, "memcpy" if stub else "g", STUB if stub else TEXT + 0x200, stub)
        test(data)
        test(data, False)
        for stub in (True, False):
            with self.assertRaisesRegex(ValueError, ("the linker's stub of memcpy" if stub else "^g") + ": another load segment replaces this code"):
                sections, segments = listing.tables(data)
                listing.in_memory(self.with_segment(data, 0x1f00), sections, segments, "memcpy" if stub else "g", STUB if stub else TEXT + 0x200, stub)

    def test_the_stub_of_a_program_with_a_loader(self):
        data = program(closed=((DATA, 8),))
        self.assertEqual(stubs.slot_of(constants.Fixed(program()), STUB), SLOT)
        with self.assertRaisesRegex(ValueError, "the stub at .* shares a page of 65536 bytes with something that is not code"):
            stubs.slot_of(constants.Fixed(self.with_segment(data, 0x3000)), STUB)


if __name__ == "__main__":
    unittest.main()
