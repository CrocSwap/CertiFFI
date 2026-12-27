# SPDX-License-Identifier: Apache-2.0
"""Tests of the reader for files that are loaded at any address. Each wrong file differs in one point from one that is accepted."""
import struct
import unittest

from . import listing, shifted

ADD, RET = 0x8B010000, 0xD65F03C0
TEXT, DATA, SIZE = 0x1000, 0x10000000, 0x1000       # The code, the segment that can be written, and its bytes
ALIGN = 1 << 16                                             # Of the segments; the bytes of the second one begin there in the file
TABLES, DYNAMIC, GOT, FREE = 0x400, DATA, DATA + 0x800, DATA + 0x900
RELATIVE, COPY, TLSDESC = 1027, 1024, 1031


def note(bits, kind=0xc0000000):
    return struct.pack("<III4sIIII", 4, 16, 5, b"GNU\0", kind, 4, bits, 0)


def program(words=(ADD, RET), *, relocations=((FREE, RELATIVE, 0),), relr=(), tags=(), without=(), change=None, loads=None, kind=3, place=TEXT, info=0x12,
            loader=None, notes=None, table=11, symbols=(), size=None, closed=None):
    """A file with a segment for code at 0 and one for data at DATA. `change` maps a tag of the table for the loader to another value."""
    code = struct.pack(f"<{len(words)}I", *words)
    rela = b"".join(struct.pack("<QQq", at, sym << 32 | what, 0) for at, what, sym in relocations)
    short = struct.pack(f"<{len(relr)}Q", *relr)
    names = b"\0f\0g\0"
    syms = bytes(24) + struct.pack("<IBBHQQ", 1, info, 0, 1, place, len(code) if size is None else size) + b"".join(symbols)
    assert len(rela) + len(short) < 0x400
    known = {7: TABLES, 8: len(rela), 9: 24, 6: 0xa00, 3: GOT} | ({36: TABLES + len(rela), 35: len(short), 37: 8} if relr else {}) | (change or {})
    entries = [(t, v) for t, v in known.items() if t not in without] + list(tags)
    dynamic = b"".join(struct.pack("<QQ", *e) for e in entries) + (b"" if "end" in without else bytes(16))
    extra = [(shifted.INTERP, 0x900, loader)] * (loader is not None) + [(shifted.PROPERTY, 0x980, notes)] * (notes is not None)
    loads = loads or [(5, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)]
    heads = [struct.pack("<IIQQQQQQ", 1, flags, off, at, at, n, m, align) for flags, at, off, n, m, align in loads]
    heads += [struct.pack("<IIQQQQQQ", 2, 6, ALIGN, DYNAMIC, DYNAMIC, len(dynamic), len(dynamic), 8)]
    heads += [struct.pack("<IIQQQQQQ", k, 4, off, off, off, len(raw), len(raw), 8) for k, off, raw in extra]
    heads += [struct.pack("<IIQQQQQQ", shifted.RELRO, 4, at, at, at, n, n, 1) for at, n in closed or ()]
    data = bytearray(ALIGN + SIZE)
    for at, raw in [(64, b"".join(heads)), (TABLES, rela + short), (0xa00, syms), (0xb00, names), (TEXT, code), (ALIGN, dynamic)] + [(o, r) for _, o, r in extra]:
        data[at:at + len(raw)] = raw
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    sections = (row(*[0] * 10) + row(0, 1, 6, TEXT, TEXT, 0x1000, 0, 0, 4, 0) + row(0, table, 2, 0xa00, 0xa00, len(syms), 3, 1, 8, 24) +
                row(0, 3, 2, 0xb00, 0xb00, len(names), 0, 0, 1, 0))
    data[0:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, 183, 1, 0, 64, len(data), 0, 64, 56, len(heads), 64, 4, 3)
    return bytes(data) + sections


class Reader(unittest.TestCase):
    def accepted(self, **how):
        self.assertEqual(shifted.function(program(**how), "f"), (TEXT, [ADD, RET]))

    def refused(self, why, **how):
        with self.assertRaisesRegex(ValueError, why):
            shifted.function(program(**how), "f")

    def test_a_right_file(self):
        self.accepted()
        self.accepted(table=2)                                  # The table of all symbols
        self.accepted(relocations=())
        self.accepted(relocations=((FREE, TLSDESC, 0), (DATA + SIZE - 8, RELATIVE, 0)))
        self.accepted(relr=(FREE, 0b111))
        self.accepted(tags=((0x6ffffef7, FREE), (0x6ffffef6, TEXT)))

    def test_only_this_kind_of_file_is_taken(self):
        self.assertTrue(shifted.movable(program()))
        self.assertFalse(shifted.movable(program(kind=2)))
        self.refused("any address", kind=2)

    def test_a_relocation_in_the_code(self):
        code = "code or not in a segment"
        for at in (TEXT, TEXT + 4, TEXT - 8, TEXT + 0x800, 0, 0x2000 - 4, DATA - 4, DATA + SIZE - 4, DATA + SIZE, 2**64 - 4):
            with self.subTest(at=hex(at)):
                self.refused(code, relocations=((FREE, RELATIVE, 0), (at, RELATIVE, 0)))
        self.refused(code, relocations=((DATA + SIZE - 8, TLSDESC, 0),))        # Its second half is outside.
        self.refused(code, relr=(TEXT,))
        self.refused(code, relr=(DATA + SIZE - 8, 0b11))                        # A word of bits, one place too far

    def test_the_size_of_a_copied_symbol_counts(self):
        big = struct.pack("<IBBHQQ", 3, 0x11, 0, 0, 0, SIZE)
        self.refused("code or not in a segment", relocations=((FREE, COPY, 2),), symbols=(big,))
        self.accepted(relocations=((FREE, COPY, 2),), symbols=(struct.pack("<IBBHQQ", 3, 0x11, 0, 0, 0, 16),))

    def test_places_that_no_relocation_names(self):
        self.refused("24 bytes at 0x1000", change={3: TEXT})
        self.refused("8 bytes at 0x1000", tags=((0x6ffffef7, TEXT),))

    def test_the_table_for_the_loader(self):
        self.refused("TEXTREL", tags=((30, 4),))
        self.refused("0x16, which", tags=((22, 0),))
        self.refused("does not know", tags=((0x6000000f, 0),))
        self.refused("twice", tags=((7, TABLES),))
        self.refused("old form REL", tags=((17, TABLES), (18, 16), (19, 16)))
        self.refused("old form REL", tags=((23, TABLES), (2, 24), (20, 17)))
        self.refused("no size or a wrong one", without=(8,))
        self.refused("no size or a wrong one", without=(9,))
        self.refused("no size or a wrong one", change={8: 23})
        self.refused("no size or a wrong one", change={9: 16})
        self.refused("no size or a wrong one", tags=((23, TABLES), (2, 24)))    # PLTREL is missing.
        self.refused("no bytes for an address", change={8: 24 * 2000})
        self.refused("has no end", without=("end",))
        self.refused("type 999", relocations=((FREE, 999, 0),))
        self.refused("begins without an address", relr=(0b11,))

    def test_the_segments(self):
        code, data = (5, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)
        self.refused("written and executed", loads=[(7, *code[1:]), data])
        self.refused("overlap", loads=[(5, 0, 0, 0x2000, DATA + 1, ALIGN), data])
        self.refused("overlap", loads=[(5, 0, 0, 0x2000, 0x1000, ALIGN), data])
        self.refused("first page", loads=[data, code])
        self.refused("alignment", loads=[(*code[:5], 0x800), data])
        self.refused("alignment", loads=[(*code[:5], 0x3000), data])
        self.refused("alignment", loads=[code, (6, DATA + 0x1000, ALIGN, SIZE, SIZE, ALIGN)])
        self.refused("shares a page of 65536", loads=[(5, 0, 0, 0x2000, 0x2000, 0x1000), (4, 0x3000, 0x3000, 16, 16, 0x1000), data])
        self.refused("something that is not code", loads=[(4, *code[1:]), data])

    def test_a_range_that_the_loader_makes_read_only(self):
        self.accepted(closed=((DATA, SIZE),))
        for at, size in ((TEXT, 4), (TEXT + 8, 1), (0, 1), (0xffff, 1), (0, DATA + SIZE)):
            with self.subTest(at=hex(at)):
                self.refused("RELRO", closed=((at, size),))

    def test_the_function(self):
        self.refused("GNU_IFUNC", info=0x1a)
        self.refused("no function named f", info=0x11)
        self.refused("2 functions named f", symbols=(struct.pack("<IBBHQQ", 1, 0x12, 0, 1, TEXT + 4, 4),))
        self.refused("whole instructions", size=6)
        self.refused("whole instructions", place=TEXT + 2)
        self.refused("one code section", place=0x800)

    def test_what_is_not_supported_yet(self):
        for word, why in ((0x10000000, "ADR"), (0x90000000, "ADR"), (0x58000040, "beside the code"), (0x18000040, "beside the code"), (0x94000001, "calls"),
                          (0xD63F0200, "calls a function or jumps"), (0xD61F0200, "calls a function or jumps"), (0x14000100, "tail call"),
                          (0x17FFFFF0, "tail call")):
            with self.subTest(word=hex(word)):
                self.refused(why, words=(word, RET))
        self.assertEqual(shifted.function(program((0x14000001, RET)), "f")[1][0], 0x14000001)        # A branch inside the function

    def test_the_loader_and_the_landing_mark(self):
        read = lambda **how: shifted.File(program(**how))
        self.assertEqual(read(loader=b"/lib/ld-linux-aarch64.so.1\0").loader, "/lib/ld-linux-aarch64.so.1")
        self.assertIsNone(read().loader)
        self.refused("names a loader", loader=b"/tmp/ld.so\0")
        self.assertEqual([read(notes=n).bti for n in (None, note(1), note(3), note(2), note(1, 0xc0000001))], [False, True, True, False, False])
        self.refused("cut off", notes=note(1)[:20])

    def test_the_listing_names_the_load_address(self):
        text = listing.lean("f", TEXT, (ADD, RET), listing.rows_of("f", (ADD, RET))[0], "0" * 64, moved=True)
        self.assertIn("def code (base : BitVec 64) : Claim.Code := ⟨base + 0x1000, listing, width⟩", text)
        self.assertIn("CallSafety.Anywhere", text)
        fixed = listing.lean("f", TEXT, (ADD, RET), listing.rows_of("f", (ADD, RET))[0], "0" * 64)
        self.assertNotIn("base :", fixed.replace("(base := ", ""))
        self.assertNotIn("Anywhere", fixed)


if __name__ == "__main__":
    unittest.main()
