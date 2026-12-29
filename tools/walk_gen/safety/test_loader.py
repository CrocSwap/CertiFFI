# SPDX-License-Identifier: Apache-2.0
"""Test page mapping on small images whose segments share pages."""
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest

from .linked import load_image

ADD1, ADD2, RET = 0x91000400, 0x91000800, 0xD65F03C0


def image(base=0x80000000, second=None, *, align=0x1000, other=ADD2, perms=5, section=6, before=(), after=()):
    """`bump` lies at base+0x200. The file's second page holds `other` at that offset.
    `before` and `after`: the types of more symbols with the name `bump`, before and after the function's. A type None drops the function."""
    page = bytearray(0x1000)
    struct.pack_into("<2I", page, 0x200, ADD1, RET)
    twin = bytearray(0x1000)
    struct.pack_into("<2I", twin, 0x200, other, RET)
    loads = [(perms, 0, base, 0x300, 0x300, align)] + ([second] if second else [])
    header = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack(
        "<HHIQQQIHHHHHH", 2, 183, 1, base+0x200, 64, 0x2000, 0, 64, 56, len(loads), 64, 4, 0)
    program = b"".join(struct.pack("<IIQQQQQQ", 1, flags, off, va, va, filesz, memsz, al)
                       for flags, off, va, filesz, memsz, al in loads)
    page[:len(header+program)] = header + program
    names = b"\0bump\0"
    def more(types):
        return b"".join(struct.pack("<IBBHQQ", 1, t, 0, 1, base+0x240, 4) for t in types if t is not None)
    function = b"" if None in before else struct.pack("<IBBHQQ", 1, 0x12, 0, 1, base+0x200, 8)
    symbols = bytes(24) + more(before) + function + more(after)
    tail = 0x2000 + 4*64
    sections = bytes(64) + b"".join(struct.pack("<IIQQQQIIQQ", *s) for s in (
        (0, 1, section, base+0x200, 0x200, 8, 0, 0, 4, 0),
        (0, 2, 0, 0, tail, len(symbols), 3, 1, 8, 24),
        (0, 3, 0, 0, tail+len(symbols), len(names), 0, 0, 1, 0)))
    return bytes(page + twin) + sections + symbols + names


class LoaderTests(unittest.TestCase):
    def load(self, data):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "image.elf"
            path.write_bytes(data)
            return load_image(path, ["bump"])["bump"].words

    def test_ordinary(self):
        base = 0x80000000
        for second in (None, (6, 0x1400, base + 16 * 4096 + 0x1400, 16, 16, 0x1000),
                       (6, 0x1400, base + 16 * 4096 + 0x1400, 16, 0x8000, 0x1000)):
            self.assertEqual(self.load(image(second=second)), (ADD1, RET))

    def test_a_variable_with_the_name_of_the_function(self):
        """A static program can have a private variable of the C library with the same name, for example `once`."""
        for kind in (1, 3, 4, 5, 6):  # data, section, file, common, thread-local
            with self.subTest(kind=kind):
                self.assertEqual(self.load(image(before=(kind,))), (ADD1, RET))
                self.assertEqual(self.load(image(after=(kind,))), (ADD1, RET))
                self.assertEqual(self.load(image(before=(kind, 1), after=(kind,))), (ADD1, RET))
                with self.assertRaisesRegex(ValueError, "^not a function: bump$"):
                    self.load(image(before=(None, kind)))
        # Two functions stay ambiguous, with and without a variable. An assembler symbol without a type may be the function.
        for more in (dict(before=(2,)), dict(after=(2,)), dict(before=(1, 2)), dict(before=(2,), after=(1,)), dict(after=(0,)), dict(before=(1,), after=(0,))):
            with self.subTest(more), self.assertRaisesRegex(ValueError, "^ambiguous symbol bump$"):
                self.load(image(**more))
        for more in (dict(before=(0,)), dict(before=(1, 0)), dict(before=(None, 0)), dict(before=(None, 1, 0))):
            with self.subTest(more), self.assertRaisesRegex(ValueError, "^not a function: bump$"):
                self.load(image(**more))
        # A function that the loader picks (IFUNC) keeps its own message.
        for more in (dict(before=(None, 10)), dict(before=(None, 1, 10)), dict(before=(None, 10, 1))):
            with self.subTest(more), self.assertRaisesRegex(ValueError, "IFUNC"):
                self.load(image(**more))

    def test_writable_code(self):
        for change in (dict(perms=7), dict(section=7)):
            with self.subTest(change), self.assertRaisesRegex(ValueError, "code of bump is loaded writable.*without -N"):
                self.load(image(**change))

    def test_execute_only_code(self):
        with self.assertRaisesRegex(ValueError, "code of bump can be executed but not read.*flags R and E"):
            self.load(image(perms=1))

    def test_shared_page(self):
        base = 0x80000000
        for name, second, kind in (
                ("later file page", (5, 0x1400, base+0x400, 16, 16, 0x1000), "replaces"),
                ("alignment is not trusted", (5, 0x1400, base+0x400, 16, 16, 1), "replaces"),
                ("cleared tail", (6, 0x100, base+0x100, 16, 32, 0x1000), "replaces"),
                ("anonymous pages", (6, 0x1f00, base-0x100, 0, 0x200, 0x1000), "replaces"),
                ("no file bytes, starts inside the page", (6, 0x400, base+0x400, 0, 64, 0x1000), "replaces"),
                ("the same, executable, other file page", (5, 0x1400, base+0x400, 0, 64, 0x1000), "replaces"),
                ("the same, empty", (5, 0x1400, base+0x400, 0, 0, 0x1000), "replaces"),
                ("no file bytes, offset behind the end of the file", (6, 0x90000400, base+0x400, 0, 64, 0x1000), "replaces"),
                ("no file bytes, same 16 KiB page", (6, 0x1010, base+0x1010, 0, 64, 0x1000), "replaces.*16384-byte"),
                ("not executable", (4, 0x400, base+0x400, 16, 16, 0x1000), "permissions"),
                ("writable", (7, 0x400, base+0x400, 16, 16, 0x1000), "permissions")):
            with self.subTest(name), self.assertRaisesRegex(ValueError, kind):
                self.load(image(second=second))

    def test_unmappable(self):
        with self.assertRaisesRegex(ValueError, "no page size"):
            self.load(image(0x80000008, align=8))
        # A segment without file bytes needs no congruent offset.
        self.assertEqual(self.load(image(second=(6, 0x123, 0x80011450, 0, 64, 1))), (ADD1, RET))
        # Its offset may lie behind the end of the file, too, if no code stands in its page.
        self.assertEqual(self.load(image(second=(6, 0x90000400, 0x80010400, 0, 64, 0x1000))), (ADD1, RET))
        with self.assertRaisesRegex(ValueError, "invalid load segment"):
            self.load(image(second=(6, 0x90000400, 0x80010400, 8, 64, 0x1000)))
        # An empty segment at the start of a page takes no page.
        self.assertEqual(self.load(image(second=(5, 0x1000, 0x80000000, 0, 0, 0x1000))), (ADD1, RET))

    def test_larger_granule(self):
        # Distinct 4 KiB pages can share a 16 KiB page.
        base = 0x80000000
        far = (5, 17 * 4096, base+0x1000, 16, 16, 0x1000)
        with self.assertRaisesRegex(ValueError, "16384-byte"):
            self.load(image(second=far) + bytes(18 * 4096))
        # Permissions follow the same rule, although the segment declares 4 KiB alignment.
        near = (4, 0x1000, base+0x1000, 16, 16, 0x1000)
        with self.assertRaisesRegex(ValueError, "permissions.*16384-byte"):
            self.load(image(second=near))
        # Move the same segment one 64 KiB page away, preserving its page offset.
        flags, offset, va, filesz, memsz, align = near
        apart = (flags, offset, va + 64 * 1024, filesz, memsz, align)
        self.assertEqual(self.load(image(second=apart)), (ADD1, RET))


if __name__ == "__main__":
    unittest.main()
