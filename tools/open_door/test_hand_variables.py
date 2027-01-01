# SPDX-License-Identifier: Apache-2.0
"""Tests of variables without a symbol: --variable NAME=ADDRESS:BYTES. Each wrong case differs in one point from a right one."""
import struct
import unittest

from . import shifted, stack_guard, test_joint_files, variables
from .test_shifted import ALIGN, DATA, SIZE
from .test_stack_guard import FAIL_SLOT, GLOB_DAT, GOT, JUMP_SLOT, RELATIVE, SLOT

BSS, TABLE = DATA + ALIGN, DATA + 0x900                            # Behind what the loader closes, and in it.
TLSDESC = 1031


def program(name=b".data.rel.ro", at=TABLE, size=0x40, *, more=(), objects=(), closed=((DATA, ALIGN),), tags=(), jmprel=()):
    """A program with one section `name` at `at`. `more`: what the loader writes besides the stack guard's slot."""
    data = bytearray(test_joint_files.file(relocations=((SLOT, GLOB_DAT, 1, 0), *more), objects=[("first", at, 0), ("last", at + size, 0), *objects], closed=closed, tags=tags, more=jmprel))
    begin, = struct.unpack_from("<Q", data, 0x28)
    row, strings = begin + 5 * 64, begin + 4 * 64
    where, = struct.unpack_from("<Q", data, strings + 24)
    length, = struct.unpack_from("<Q", data, strings + 32)
    data[where + length:where + length + len(name) + 1] = name + b"\0"
    struct.pack_into("<Q", data, strings + 32, length + len(name) + 1)
    struct.pack_into("<II", data, row, length, 1 if at < BSS else 8)
    struct.pack_into("<QQ", data, row + 24, at - DATA + ALIGN if at < BSS else 0, size)
    # The two marks only give the section its extent. They are not symbols of variables.
    table, room = struct.unpack_from("<QQ", data, begin + 2 * 64 + 24)
    for place in range(table, table + room, 24):
        start, bytes_ = struct.unpack_from("<QQ", data, place + 8)
        if bytes_ == 0 and start in (at, at + size):
            struct.pack_into("<I", data, place, 0)
    return bytes(data)


def read(data, text, written=None):
    name, _, at, size = variables.asked(text)
    return variables.read(data, [(name, written, at, size)])[0]


class HandGiven(unittest.TestCase):
    def refused(self, why, data, text):
        with self.assertRaisesRegex(ValueError, why):
            read(data, text)

    def test_a_pointer_in_relro_can_only_be_read(self):
        one = read(program(more=((TABLE + 8, RELATIVE, 0, BSS),)), f"table={TABLE + 8:#x}:8")
        self.assertEqual((one.at, one.size, one.section, one.can_write, one.closed), (TABLE + 8, 8, ".data.rel.ro", False, True))    # can_write goes to the kernel.
        self.assertEqual(one.filled, ((TABLE + 8, 8),))
        said = "\n".join(variables.lines([one], [False]))
        for part in ("the loader writes 8 bytes into it before the program starts", "can hold for one load address only", "closed for writing after the start (RELRO)", "A person chose the name table"):
            self.assertIn(part, said)

    def test_data_in_relro_can_only_be_read_too(self):
        one = read(program(b".data"), f"x={TABLE + 8:#x}:8")
        self.assertEqual((one.section, one.can_write, one.closed), (".data", False, True))
        one = read(program(b".data", closed=()), f"x={TABLE + 8:#x}:8")
        self.assertEqual((one.section, one.can_write, one.closed), (".data", True, False))

    def test_behind_relro_on_the_same_page(self):
        # The page of 64 KiB is shared, but the variable itself isn't closed: only reading is allowed, and nobody says that it is closed.
        data = program(b".data", closed=((DATA, TABLE - DATA),))
        one = read(data, f"x={TABLE + 8:#x}:8")
        self.assertEqual((one.can_write, one.closed, one.beside), (False, False, True))
        said = "\n".join(variables.lines([one], [False]))
        self.assertIn("x: it shares a 64 KiB page with memory that is closed after the start (RELRO), so the statement may only read it.", said)
        self.assertNotIn("closed for writing", said)
        inside = read(program(b".data"), f"x={TABLE + 8:#x}:8")
        self.assertEqual((inside.closed, inside.beside), (True, False))

    def test_an_address_in_data_that_may_change(self):
        data = program(b".bss", BSS, 0x40, more=((BSS + 16, RELATIVE, 0, BSS),))
        one = read(data, f"list={BSS + 8:#x}:24", True)
        self.assertEqual((one.can_write, one.closed, one.filled), (True, False, ((BSS + 16, 8),)))
        self.assertNotIn("RELRO", "\n".join(variables.lines([one], [True])))
        self.refused("overlaps only a part of the 8 bytes", data, f"list={BSS + 20:#x}:12")
        self.refused("overlaps only a part of the 8 bytes", data, f"list={BSS + 8:#x}:12")
        plain = read(data, f"other={BSS + 24:#x}:8", True)
        self.assertEqual(plain.filled, ())
        self.assertNotIn("the loader writes", "\n".join(variables.lines([plain], [True])))

    def test_what_the_loader_may_write_later(self):
        for why, data in (("jump slot", program(jmprel=((TABLE + 8, JUMP_SLOT, 3, 0),))),
                          ("thread descriptor", program(more=((TABLE + 8, TLSDESC, 0, 0),))),
                          ("its second half", program(more=((TABLE, TLSDESC, 0, 0),))),
                          ("the place for thread descriptors", program(tags=((shifted.TLSDESC_GOT, TABLE + 8),)))):
            with self.subTest(why=why):
                self.refused("which the loader may write while the program runs", data, f"table={TABLE + 8:#x}:8")
        self.refused("overlaps 24 bytes at .*, which the loader may write while the program runs", program(at=GOT, size=24), f"head={GOT + 8:#x}:8")

    def test_a_copy_that_begins_before_the_variable(self):
        data = program(b".bss", BSS, 0x40, more=((BSS, stack_guard.COPY, 1, 0),))
        self.refused("a variable of another library", data, f"part={BSS + 4:#x}:4")
        self.assertEqual(read(data, f"behind={BSS + 8:#x}:8").at, BSS + 8)

    def test_the_size_and_what_the_file_shows(self):
        data = program(b".bss", BSS, 0x40, objects=(("count", BSS + 0x20, 8),))
        one = read(data, f"list={BSS + 8:#x}:8")
        self.assertEqual(one.until, BSS + 0x20)
        self.assertIn(f"No symbol and no end of the section comes before {BSS + 0x20:#x}, but that is no sign", "\n".join(variables.lines([one], [False])))
        self.assertEqual(read(data, f"list={BSS + 0x28:#x}:8").until, BSS + 0x40)
        self.refused("overlaps the symbol count", data, f"list={BSS + 0x18:#x}:16")
        self.refused("must lie inside one|does not fit inside section", data, f"list={BSS + 0x38:#x}:16")

    def test_other_sections_stay_refused(self):
        for name in (b".got", b".got.plt", b".rodata", b".init_array", b".dynamic"):
            with self.subTest(name=name):
                self.refused("must lie inside one .data, .bss or .data.rel.ro section", program(name), f"x={TABLE + 8:#x}:8")
        self.assertLess(TABLE, DATA + SIZE)
        self.assertNotIn(FAIL_SLOT, range(TABLE, TABLE + 0x40))

    def test_the_advice_names_the_option(self):
        for data in (program(more=((TABLE + 8, RELATIVE, 0, BSS),)), program(b".data", closed=())):
            self.assertIn(f"If it is a variable, give --variable NAME={TABLE + 8:#x}:BYTES, with its number of bytes", shifted.File(data).advice(TABLE + 8, True))
            self.assertNotIn("--variable", shifted.File(data).advice(TABLE + 8, False))
        self.assertEqual(shifted.File(program(b".got")).advice(TABLE + 8, True), "")

    def test_a_variable_with_a_symbol_gets_the_lines_too(self):
        data = program(b".bss", BSS, 0x40, more=((BSS + 0x20, RELATIVE, 0, BSS),), objects=(("list", BSS + 0x20, 8),))
        one, = variables.read(data, [("list", True, None)])
        said = "\n".join(variables.lines([one], [True]))
        self.assertIn("list: the loader writes 8 bytes into it", said)
        self.assertNotIn("A person chose", said)


if __name__ == "__main__":
    unittest.main()
