# SPDX-License-Identifier: Apache-2.0
"""Tests of the reader for constants. Each wrong file or request differs in one point from one that is accepted."""
import struct
import unittest

from . import constants, shifted
from .test_open_door import PC, program as static
from .test_shifted import ALIGN, DATA, FREE, RELATIVE, SIZE, TEXT, program

PRICE = struct.pack("<4H", 3, 10, 25, 70)
AT = 0x1800                     # In the segment for code, behind the code. Older linkers put constants there.
CODES = [("f", TEXT, 2)]
R, RX, RW = 4, 5, 6


def filled(data, *pieces):
    data = bytearray(data)
    for place, raw in pieces:
        data[place:place + len(raw)] = raw
    return bytes(data)


def loads(*more, base=0):
    """The two segments of test_shifted.program, and more behind them: (flags, address, place in the file, bytes in the file, bytes in memory, alignment)."""
    return [(RX, base, 0, 0x2000, 0x2000, ALIGN), (RW, DATA, ALIGN, SIZE, SIZE, ALIGN), *more]


class Constants(unittest.TestCase):
    def read(self, *wanted, codes=CODES, at=AT, raw=PRICE, place=None, **how):
        data = filled(program(**how), (at if place is None else place, raw))
        return constants.read(data, wanted or [("price", at, len(raw))], codes)

    def refused(self, why, *wanted, **how):
        with self.assertRaisesRegex(ValueError, why):
            self.read(*wanted, **how)

    def test_a_right_one(self):
        for kind in (3, 2):         # At any address, and with fixed addresses
            with self.subTest(kind=kind):
                self.assertEqual([constants.Constant("price", AT, PRICE)], self.read(kind=kind))
                self.assertEqual([AT, AT + 4], [c.at for c in self.read(("a", AT, 4), ("b", AT + 4, 4), kind=kind)])
                # Two constants may overlap: a linker puts the text "ab" into the end of "xab".
                self.assertEqual([PRICE, PRICE[2:]], [c.raw for c in self.read(("a", AT, 8), ("b", AT + 2, 6), kind=kind)])

    def test_the_bytes_are_those_of_the_file(self):
        self.assertEqual(b"\x03\0\x0b\0\x19\0\x46\0", self.read(raw=PRICE.replace(b"\x0a", b"\x0b"))[0].raw)
        self.assertEqual(PRICE[4:] + bytes(4), self.read(("price", AT + 4, 8))[0].raw)

    def test_a_segment_of_its_own(self):
        own = (R, 0x20000000, 0x3000, 0x800, 0x800, 4096)
        self.assertEqual(PRICE, self.read(("price", 0x20000100, 8), place=0x3100, loads=loads(own))[0].raw)

    def test_memory_that_can_be_written(self):
        for kind in (3, 2):
            self.refused("price lies in memory that can be written", ("price", FREE + 16, 8), kind=kind)
            # .data.rel.ro: the loader closes it when it is done, but before that it was open.
            self.refused("price lies in memory that can be written", ("price", FREE + 16, 8), kind=kind, closed=[(DATA, 0x1000)])
            self.refused("price lies in memory that can be written", ("price", FREE, 8), kind=kind)     # With a relocation inside

    def test_memory_that_cannot_be_read(self):
        for kind in (3, 2):
            self.refused("price lies in memory that can't be read", kind=kind, loads=[(1, *loads()[0][1:]), loads()[1]])

    def test_a_page_shared_with_another_segment(self):
        for flags in (RW, R, RX):
            near = (flags, 0x2000, 0x2000, 0x100, 0x100, 4096)
            for kind in (3, 2):
                with self.subTest(flags=flags, kind=kind):
                    self.refused("price shares a page of 65536 bytes with another segment", kind=kind, loads=[loads()[0], near, loads()[1]])
        far = (RW, 0xf000, 0xf000, 0x100, 0x100, 4096)              # Another page of 4,096 bytes, the same of 65,536
        self.refused("shares a page", loads=[loads()[0], far, loads()[1]])
        self.assertTrue(self.read(loads=[loads()[0], (RW, constants.PAGE, 0x3000, 0x100, 0x100, 4096), loads()[1]]))

    def test_a_page_that_the_loader_closes(self):
        for kind in (3, 2):
            for start in (0x2000, 0xffff, 0):
                self.refused("closes later", kind=kind, closed=[(start, 1)])
            self.assertTrue(self.read(kind=kind, closed=[(constants.PAGE, 0x1000)]))

    def test_a_place_without_bytes(self):
        self.refused("does not lie in one load segment", ("price", 0x2000, 8))
        self.refused("does not lie in one load segment", ("price", 0x1ffc, 8))
        self.refused("does not lie in one load segment", ("price", 0x30000000, 8))
        zeros = [(RX, 0, 0, 0x2000, 0x3000, ALIGN), loads()[1]]
        self.refused("goes beyond the bytes that the file has", ("price", 0x2000, 8), loads=zeros)
        self.refused("goes beyond the bytes that the file has", ("price", 0x1ffc, 8), loads=zeros)

    def test_a_wrong_request(self):
        self.refused("price has no bytes", ("price", AT, 0))
        self.refused("price has no bytes", ("price", AT, -8))
        self.refused("begins at distance 0", ("price", 0, 8))
        self.refused("begins at distance 0", ("price", -8, 8))
        self.refused("ends above 2", ("price", 2**54 - 4, 8))
        self.refused("price is named twice", ("price", AT, 8), ("price", AT + 8, 8))
        self.refused("a and b are the same bytes", ("a", AT, 8), ("b", AT, 8))

    def test_beside_the_code(self):
        self.assertTrue(self.read(("pool", TEXT + 8, 8)))                                    # Directly behind the last instruction
        self.refused("pool shares bytes with the code of f", ("pool", TEXT + 7, 8))
        self.refused("pool shares bytes with the code of f", ("pool", TEXT - 7, 8))
        self.assertTrue(self.read(("pool", TEXT - 8, 8)))
        self.refused("price shares bytes with the code of g", codes=CODES + [("g", AT + 4, 1)])

    def test_a_file_that_is_refused(self):
        for kind in (3, 2):
            with self.subTest(kind=kind):
                self.refused("which is code or not in a segment that can be written", kind=kind, relocations=((AT, RELATIVE, 0),))
                self.refused("changes the code of this file", kind=kind, tags=((30, 4),))
                self.refused("a loader that this script does not know", kind=kind, loader=b"/lib/other.so\0")
                self.refused("written and executed", kind=kind, loads=[(7, 0, 0, 0x2000, 0x2000, ALIGN), loads()[1]])
                self.refused("overlap", kind=kind, loads=[loads()[0], (RW, 0x1000, ALIGN, SIZE, SIZE, 4096), loads()[1]])
        self.refused("not an ELF64 program for AArch64 with fixed addresses", kind=1)
        with self.assertRaisesRegex(ValueError, "not a little-endian ELF64 file"):
            constants.read(b"\x7fELF\x01" + bytes(100), [("price", AT, 8)], CODES)
        good = program(kind=2)
        for cut in (70, 200):
            with self.assertRaisesRegex(ValueError, "cut off"):
                constants.read(good[:cut], [("price", AT, 8)], CODES)

    def test_a_segment_with_nothing_in_the_file(self):
        """Only variables that start as 0: the offset of the segment may lie behind the end of the file. Linux puts whole pages of zeros there."""
        far, end = 40 * ALIGN, 0x1c00
        for kind in (3, 2):
            with self.subTest(kind=kind):
                self.read(kind=kind, loads=loads((RW, DATA + 4 * ALIGN, far, 0, 64, ALIGN)))
                self.refused("don't fit the file", kind=kind, loads=loads((RW, DATA + 4 * ALIGN, far, 8, 64, ALIGN)))
                self.refused("price shares a page", kind=kind, loads=[(RX, 0, 0, end, end, ALIGN), (RW, end, far + end, 0, 64, 4096), loads()[1]])

    def test_a_file_with_wrong_tables(self):
        def changed(at, form, value):
            data = bytearray(program(kind=2))
            struct.pack_into(form, data, at, value)
            return bytes(data)
        symbols, = struct.unpack_from("<Q", program(kind=2), 40)
        for at, form, value, why in ((56, "<H", 0, "no usable table of segments"), (58, "<H", 40, "no usable table of segments"),
                                     (symbols + 2 * 64 + 56, "<Q", 16, "a table of symbols has a wrong form"),
                                     (symbols + 2 * 64 + 40, "<I", 9, "a table of symbols has a wrong form")):
            with self.subTest(at=at), self.assertRaisesRegex(ValueError, why):
                constants.symbol(constants.opened(changed(at, form, value)), "g")
        data = bytearray(program(kind=2))
        for i in range(2):                                          # Two segments that Linux doesn't load
            struct.pack_into("<I", data, 64 + 56 * i, 0)
        with self.assertRaisesRegex(ValueError, "no load segment"):
            constants.opened(bytes(data))

    def test_a_static_program_has_no_table_for_the_loader(self):
        data = static({"f": (0x8B010000, 0xD65F03C0), "g": (1, 2)})
        self.assertEqual(struct.pack("<2I", 1, 2), constants.read(data, [("table", PC + 8, 8)], [("f", PC, 2)])[0].raw)

    def test_a_loader_needs_its_table(self):
        whole = bytearray(program(kind=2, loader=shifted.LOADERS[0]))
        self.assertTrue(constants.opened(bytes(whole)))
        at = 64 + 2 * 56                                            # The entry for the loader's table becomes one without a meaning.
        self.assertEqual(shifted.DYNAMIC, struct.unpack_from("<I", whole, at)[0])
        struct.pack_into("<I", whole, at, 0)
        with self.assertRaisesRegex(ValueError, "exactly one table for the loader"):
            constants.opened(bytes(whole))


class Names(unittest.TestCase):
    def symbol(self, name, *symbols, **how):
        rows = [struct.pack("<IBBHQQ", label, info, 0, section, at, size) for label, info, section, at, size in symbols]
        return constants.symbol(constants.opened(program(symbols=rows, **how)), name)

    def test_one_table(self):
        for kind in (3, 2):
            self.assertEqual((AT, 8), self.symbol("g", (3, 0x01, 1, AT, 8), kind=kind))
            self.assertEqual((AT, 8), self.symbol("g", (3, 0x11, 1, AT, 8), (3, 0x01, 1, AT, 8), kind=kind))     # The same one twice

    def test_none_or_two(self):
        with self.assertRaisesRegex(ValueError, "no table or variable named h"):
            self.symbol("h", (3, 0x01, 1, AT, 8))
        with self.assertRaisesRegex(ValueError, "no table or variable named f"):     # f is a function.
            self.symbol("f", (3, 0x01, 1, AT, 8))
        with self.assertRaisesRegex(ValueError, "no table or variable named g"):     # Defined in another file
            self.symbol("g", (3, 0x11, 0, AT, 8))
        with self.assertRaisesRegex(ValueError, "2 tables or variables named g, at 0x1800, 0x1900"):
            self.symbol("g", (3, 0x01, 1, AT + 0x100, 8), (3, 0x01, 1, AT, 8))

    def test_a_name_without_an_end(self):
        file = constants.opened(program(symbols=[struct.pack("<IBBHQQ", 3, 0x01, 0, 1, AT, 8)]))
        self.assertEqual((AT, 8), constants.symbol(file, "g"))
        rows = [list(row) for row in file.sections]
        link = next(row[6] for row in rows if row[1] in (2, 11))
        rows[link][5] -= 1          # The table of names now ends behind the letter g.
        file.sections = [tuple(row) for row in rows]
        for name in ("g", ""):
            with self.assertRaisesRegex(ValueError, "a name in the table of symbols has no end"):
                constants.symbol(file, name)


    def test_dyn_named_table_and_relocation_checks(self):
        sym_g = struct.pack("<IBBHQQ", 3, 0x11, 0, 1, AT, 8)
        data = filled(program(symbols=(sym_g,)), (AT, PRICE))
        at, size = constants.symbol(constants.opened(data), "g")
        self.assertEqual((at, size), (AT, 8))
        self.assertEqual([constants.Constant("g", AT, PRICE)], constants.read(data, [("g", at, size)], CODES))
        # A relocation targeting a constant in the RX segment is refused by shifted.File.changed.
        bad = filled(program(relocations=((AT, RELATIVE, 0),)), (AT, PRICE))
        with self.assertRaisesRegex(ValueError, "code or not in a segment"):
            constants.read(bad, [("g", AT, 8)], CODES)


if __name__ == "__main__":
    unittest.main()
