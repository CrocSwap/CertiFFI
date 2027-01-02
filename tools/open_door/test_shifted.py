# SPDX-License-Identifier: Apache-2.0
"""Tests of the reader for files that are loaded at any address. Each wrong file differs in one point from one that is accepted."""
import contextlib
import io
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import listing, pages, paths, shifted

ADD, RET = 0x8B010000, 0xD65F03C0
TEXT, DATA, SIZE = 0x1000, 0x10000000, 0x1000       # The code, the segment that can be written, and its bytes
ALIGN = 1 << 16                                             # Of the segments; the bytes of the second one begin there in the file
TABLES, DYNAMIC, GOT, FREE = 0x400, DATA, DATA + 0x800, DATA + 0x900
RELATIVE, COPY, TLSDESC = 1027, 1024, 1031


def note(bits, kind=0xc0000000):
    return struct.pack("<III4sIIII", 4, 16, 5, b"GNU\0", kind, 4, bits, 0)


def program(words=(ADD, RET), *, relocations=((FREE, RELATIVE, 0),), relr=(), tags=(), without=(), change=None, loads=None, kind=3, place=TEXT, info=0x12,
            loader=None, notes=None, table=11, symbols=(), size=None, closed=None, names=b"\0f\0g\0", extra_sections=()):
    """A file with a segment for code at 0 and one for data at DATA. `change` maps a tag of the table for the loader to another value."""
    code = struct.pack(f"<{len(words)}I", *words)
    rela = b"".join(struct.pack("<QQq", at, sym << 32 | what, 0) for at, what, sym in relocations)
    short = struct.pack(f"<{len(relr)}Q", *relr)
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
                row(0, 3, 2, 0xb00, 0xb00, len(names), 0, 0, 1, 0) + b"".join(row(*s) for s in extra_sections))
    data[0:64] = b"\x7fELF\x02\x01\x01" + bytes(9) + struct.pack("<HHIQQQIHHHHHH", kind, 183, 1, 0, 64, len(data), 0, 64, 56, len(heads), 64, 4 + len(extra_sections), 3)
    return bytes(data) + sections


def first(words):
    """The first use of the address that the first instruction takes, or None."""
    found, _ = pages.uses(words, 0)
    return found[0][1:] if found else None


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

    def test_a_segment_with_nothing_in_the_file(self):
        data, far = (6, DATA, ALIGN, SIZE, SIZE, ALIGN), 40 * ALIGN
        self.accepted(loads=[(5, 0, 0, 0x2000, 0x2000, ALIGN), data, (6, DATA + 4 * ALIGN, far, 0, 64, ALIGN)])
        self.refused("don't fit the file", loads=[(5, 0, 0, 0x2000, 0x2000, ALIGN), data, (6, DATA + 4 * ALIGN, far, 8, 64, ALIGN)])
        # Linux puts zeros over the whole page, so over the code in it.
        self.refused("f shares a page of 4096 bytes", loads=[(5, 0, 0, 0x1c00, 0x1c00, ALIGN), (6, 0x1c00, far + 0x1c00, 0, 64, 4096), data])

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


def adr(rd, disp):
    """64-bit ADR Xrd, #disp."""
    return 0x10000000 | ((disp & 3) << 29) | (((disp >> 2) & (1 << 19) - 1) << 5) | rd


def adrp(rd, page_delta):
    """64-bit ADRP Xrd, #(page_delta << 12)."""
    return 0x90000000 | ((page_delta & 3) << 29) | (((page_delta >> 2) & (1 << 19) - 1) << 5) | rd


def add_imm(rd, rn, imm12):
    """64-bit ADD Xrd, Xrn, #imm12."""
    return 0x91000000 | ((imm12 & 0xfff) << 10) | (rn << 5) | rd


def ldr_uoff(size, rt, rn, off):
    """Unsigned-offset integer load (LDRB/LDRH/LDR w/LDR x) from [Xrn, #off]."""
    assert off % (1 << size) == 0
    return (size << 30) | 0x39400000 | (((off >> size) & 0xfff) << 10) | (rn << 5) | rt


def ldr_vec(size, rt, rn, off):
    """LDR of B, H, S, D or Q (`size` 0 to 4) from [Xrn, #off]."""
    assert off % (1 << size) == 0
    return (size & 3) << 30 | 0x3D400000 | (size >> 2) << 23 | (off >> size & 0xfff) << 10 | rn << 5 | rt


PACIASP = 0xD503233F
OLD_ADR_MSG = "instruction 0 of f takes an address in the program file (ADR or ADRP). For a file that is loaded at any address this is not supported yet"


class ConstantAddresses(unittest.TestCase):
    """Step 1 tests for PC-relative constant addresses in movable (DYN) files."""
    TAB = 0x1800
    RANGES = ((TAB, 8),)

    def accepted(self, words, ranges=RANGES, **how):
        self.assertEqual(shifted.function(program(words, **how), "f", ranges), (TEXT, list(words)))

    def refused(self, why, words, ranges=RANGES, **how):
        with self.assertRaisesRegex(ValueError, why) as stop:
            shifted.function(program(words, **how), "f", ranges)
        return str(stop.exception)

    def test_a_adr_adrp_add_and_loads_accepted(self):
        self.accepted((adr(1, 0x800), RET))
        self.accepted((adrp(1, 0), add_imm(1, 1, 0x800), RET))
        for size in (0, 1, 2, 3):                           # LDRB, LDRH, LDR w, LDR x
            with self.subTest(size=size):
                self.accepted((adrp(1, 0), ldr_uoff(size, 0, 1, 0x800), RET))

    def test_b_same_without_ranges_refused_with_old_message(self):
        cases = [(adr(1, 0x800), RET), (adrp(1, 0), add_imm(1, 1, 0x800), RET),
                 *((adrp(1, 0), ldr_uoff(size, 0, 1, 0x800), RET) for size in (0, 1, 2, 3))]
        for words in cases:
            with self.subTest(words=[hex(w) for w in words]):
                with self.assertRaises(ValueError) as stop:
                    shifted.function(program(words), "f")
                self.assertEqual(str(stop.exception), OLD_ADR_MSG)

    def test_c_one_byte_behind_and_load_past_end_refused(self):
        # Address 1 byte behind the 8-byte constant [0x1800, 0x1808)
        self.refused("0x1808", (adr(1, 0x808), RET))
        self.refused("0x1808", (adrp(1, 0), add_imm(1, 1, 0x808), RET))
        self.refused("0x1808", (adrp(1, 0), ldr_uoff(0, 0, 1, 0x808), RET))
        # Loads starting inside [0x1800, 0x1807) whose last byte lies 1 byte behind (0x1807)
        seven = ((self.TAB, 7),)
        for size, off in ((1, 0x806), (2, 0x804), (3, 0x800)):
            with self.subTest(size=size, off=hex(off)):
                self.refused("reaches past the end of the given constant", (adrp(1, 0), ldr_uoff(size, 0, 1, off), RET), ranges=seven)

    def test_c_loads_into_a_vector_register(self):
        self.assertEqual(ldr_vec(3, 0, 2, 3392), 0xFD46A040)              # ldr d0, [x2, #3392], from objdump
        self.assertEqual(ldr_vec(4, 0, 0, 16), 0x3DC00400)                # ldr q0, [x0, #16]
        for size in range(5):
            words = (adrp(2, 0), add_imm(3, 3, 0), ldr_vec(size, 0, 2, 0x800), RET)
            with self.subTest(size=size):
                self.accepted(words, ranges=((self.TAB, 1 << size),))
                self.refused("reaches past the end of the given constant" if size else "0x1800", words, ranges=((self.TAB, (1 << size) - 1),) if size else ((self.TAB + 1, 7),))
                with self.assertRaises(ValueError) as stop:
                    shifted.function(program(words), "f")
                self.assertEqual(str(stop.exception), OLD_ADR_MSG)
        store, no_such = ldr_vec(3, 0, 2, 0x800) & ~(1 << 22), ldr_vec(3, 0, 2, 0x800) | 1 << 23
        self.refused("takes a page address", (adrp(2, 0), no_such, RET))  # A number that is no instruction.
        self.accepted((adrp(2, 0), store, RET))                           # str d0, as a store of an ordinary register: only into a named place. Whether it may be written is Lean's business.
        self.refused(r"\(ADRP \+ store\) writes 8 bytes at 0x1800", (adrp(2, 0), store, RET), ranges=((self.TAB, 7),))
        page_data = (DATA - TEXT) >> 12
        self.refused("in writable memory", (adrp(2, page_data), ldr_vec(3, 0, 2, 0x500), RET))

    def test_the_next_variable_is_named(self):
        """One variable or constant is given, and the code uses another one: the message names the option again, for the joint claim alone."""
        page_data = (DATA - TEXT) >> 12
        words = (adrp(1, page_data), add_imm(1, 1, 0x500), RET)
        option = f". If it is a variable, give --variable NAME={DATA + 0x500:#x}:BYTES"
        with mock.patch.object(shifted.File, "advice", lambda self, at, joint: f". The address is {at:#x}, in memory that is written. If it is a variable, give --variable NAME={at:#x}:BYTES"):
            self.assertNotIn("--variable", self.refused("in writable memory", words))
            with self.assertRaises(ValueError) as stop:
                shifted.File(program(words)).function("f", [], self.RANGES, registers=True)
            self.assertIn("in writable memory, which cannot be a constant" + option, str(stop.exception))

    def test_d_got_relro_writable_and_other_function_refused(self):
        page_data = (DATA - TEXT) >> 12
        # GOT
        got_names = b"\0f\0g\0.got\0"
        got_sec = ((5, 1, 3, GOT, ALIGN + 0x800, 0x100, 0, 0, 8, 0),)
        self.refused(r"loader's table \(GOT\)", (adrp(1, page_data), add_imm(1, 1, 0x800), RET),
                     names=got_names, extra_sections=got_sec)
        # RELRO
        self.refused(r"RELRO", (adrp(1, page_data), add_imm(1, 1, 0x100), RET), closed=((DATA, 0x400),))
        # Writable segment (neither GOT nor RELRO)
        self.refused("in writable memory", (adrp(1, page_data), add_imm(1, 1, 0x500), RET))
        # Another function g at TEXT + 0x100
        sym_g = struct.pack("<IBBHQQ", 3, 0x12, 0, 1, TEXT + 0x100, 8)
        self.refused(r"another function \(g\)", (adr(1, 0x100), RET), symbols=(sym_g,))

    def test_e_second_named_table_refused_names_constant(self):
        sym_g = struct.pack("<IBBHQQ", 3, 0x11, 0, 1, 0x1900, 16)
        msg = self.refused("Give `--constant g`, too", (adrp(1, 0), add_imm(1, 1, 0x900), RET), symbols=(sym_g,))
        self.assertIn("`g` (0x1900, 16 bytes)", msg)

    def test_e_the_commands_with_a_table_run_to_their_end(self):
        """`listing` and `paths` read the function once more, for the warning about alignments: with the constants, too."""
        with tempfile.TemporaryDirectory() as folder:
            elf = Path(folder) / "f.so"
            elf.write_bytes(program((adrp(1, 0), ldr_uoff(0, 0, 1, 0x800), RET)))
            for module in (listing, paths):
                argv = ["x", "--elf", str(elf), "--function", "f", "--constant", "tab=0x1800:8", "--out", folder]
                with self.subTest(module=module.__name__), mock.patch.object(sys, "argv", argv), contextlib.redirect_stdout(io.StringIO()) as out:
                    self.assertFalse(module.main())
                    self.assertNotIn("ERROR", out.getvalue())
            self.assertTrue((Path(folder) / "OpenDoor/f.lean").is_file())
            self.assertTrue((Path(folder) / "OpenDoor/f/Paths.lean").is_file())

    def test_f_paciasp_refused_with_ranges_and_accepted_without(self):
        words = (PACIASP, ADD, RET)
        msg = self.refused(r"signs or checks its return address \(paciasp\)", words)
        self.assertIn("-mbranch-protection=none", msg)
        self.assertEqual(shifted.function(program(words), "f"), (TEXT, list(words)))


    def test_the_joint_claim_has_room_for_signing_beside_named_places(self):
        words = (PACIASP, adrp(1, 0), ldr_uoff(0, 0, 1, 0x800), RET)
        for allowed in (False, True):
            file = shifted.File(program(words))
            file.signed = allowed
            with self.subTest(allowed=allowed):
                if allowed:
                    self.assertEqual(file.function("f", (), [(TEXT + 0x800, 8)]), (TEXT, list(words)))
                else:
                    with self.assertRaisesRegex(ValueError, "give --joint"):
                        file.function("f", (), [(TEXT + 0x800, 8)])

    def test_what_may_stand_between_an_address_and_its_use(self):
        """gcc ends a signed function that jumps into another one with AUTIASP between ADRP and ADD. Its bits 16 to 20 are 3, but it names no x3."""
        autiasp, movi, call = 0xD50323BF, 0x4F000400, 0x94000000
        use = lambda rd: first((adrp(rd, 0), between, add_imm(rd, rd, 0x800), RET))
        for between, free in ((autiasp, (0, 3, 13, 29)), (movi, (0, 1, 8)), (call, (19, 28))):
            for rd in free:
                with self.subTest(between=hex(between), rd=rd):
                    self.assertEqual(use(rd), ("add", 0x800, 1))
        # AUTIA1716 writes x17 and reads x16, XPACLRI and AUTIASP write x30. Behind BL only x19 to x28 are what they were: x0 is the result. FMOV x0, d1 and UMOV w0, v1.s[0] write x0. BLR and RET end the scan.
        for between, rd in ((0xD503219F, 17), (0xD503219F, 16), (0xD50320FF, 30), (autiasp, 30), (call, 0), (call, 1), (call, 18), (call, 29), (call, 30), (0x9E660020, 0), (0x0E043C20, 0), (0xD63F0120, 2), (RET, 2)):
            with self.subTest(between=hex(between), rd=rd):
                self.assertIsNone(use(rd))

    def test_a_store_straight_into_a_named_place(self):
        store = lambda size, value, base, off: size << 30 | 0x39000000 | off >> size << 10 | base << 5 | value
        self.accepted((adrp(8, 0), store(2, 0, 8, 0x800), RET))
        self.accepted((adrp(8, 0), store(3, 31, 8, 0x800), RET))
        self.refused(r"\(ADRP \+ store\) writes 4 bytes at 0x1808", (adrp(8, 0), store(2, 0, 8, 0x808), RET))
        # The page address itself is stored: then it is a value, and nobody follows it.
        self.refused("takes a page address", (adrp(8, 0), store(3, 8, 8, 0x800), RET))

    def test_the_refusal_says_which_option_names_the_address(self):
        """Read-only data and code stand in one segment here, as the linker of Ubuntu lays them: the section decides. A size comes from a symbol or not at all."""
        begin = "instruction 0 of f takes an address in the program file (ADR or ADRP). For a file that is loaded at any address "
        table, count = 0x1c00, DATA + 0xa00
        symbols = lambda *rows: tuple(struct.pack("<IBBHQQ", 3, 1, 0, 1, at, size) for at, size in rows)
        def said(at, *rows, registers=True):
            code = [0, 1, 6, TEXT, TEXT, 0x800, 0, 0, 4, 0]
            words = (adr(1, at - TEXT), RET) if at < DATA else (adrp(1, at - TEXT >> 12), add_imm(1, 1, at & 0xfff), RET)
            file = shifted.File(program(words, symbols=symbols(*rows), extra_sections=((0, 1, 2, table, table, 0x100, 0, 0, 4, 0), (0, 8, 3, count, 0, 0x40, 0, 0, 8, 0))))
            file.sections = [tuple(code) if head[2] & 4 else head for head in file.sections]        # The code ends in front of the table.
            with self.assertRaises(ValueError) as stop:
                shifted.alone("f", words, TEXT, file=file, registers=registers)
            self.assertTrue(str(stop.exception).startswith(begin), str(stop.exception))
            return str(stop.exception)[len(begin):]
        never = ". If only calls that your claim leaves out need it, such as the text of an error message, name what they call with --never"
        only_read = ". If it is a table or text that is only read, give --constant "
        self.assertEqual(said(table), f"an option must name it. The address is {table:#x}{only_read}NAME={table:#x}:BYTES, with its number of bytes{never}")
        self.assertEqual(said(table, (table, 8)), f"an option must name it. The address is {table:#x}, in `g` (8 bytes){only_read}g{never}")
        self.assertEqual(said(table, (table, 8), registers=False), f"an option must name it. The address is {table:#x}, in `g` (8 bytes){only_read}g")
        self.assertEqual(said(count, (count, 8)), f"an option must name it. The address is {count:#x}, in `g` (8 bytes), in memory that is written. If it is a variable, give --variable g")
        self.assertEqual(said(count), f"this is not supported yet. The address is {count:#x}, in memory that is written")
        self.assertEqual(said(TEXT + 8), "this is not supported yet")          # code behind the function
        self.assertEqual(said(TEXT + 4, registers=False), "this is not supported yet")
        self.assertEqual(shifted.alone("f", (adr(1, 4), RET), TEXT, registers=True), [])      # No function is called. An instruction of the function itself, as GCC needs it for a `switch`.

    def test_a_number_between_adrp_and_use_is_no_register(self):
        """The bits of a number were read as registers: mov x2, #0x80 has the bits of x0 where other instructions have a register."""
        def use(rd, *between):
            return first([0x90000000 | rd, *between, 0x91004000 | rd << 5 | rd, RET])
        found = ("add", 16, 1)
        for rd, word in ((0, 0xd2801002),       # mov x2, #0x80
                         (1, 0xa94153f3),       # ldp x19, x20, [sp, #16]
                         (2, 0x91228063),       # add x3, x3, #0x8a0
                         (0, 0xf9400083),       # ldr x3, [x4]
                         (1, 0xf8010c85),       # str x5, [x4, #16]!
                         (2, 0x92400863),       # and x3, x3, #7
                         (3, 0xd3430c85),       # ubfx x5, x4, #3, #1
                         (0, 0x2a0103f6),       # mov w22, w1: the shift by 0 has the bits of x0
                         (3, 0xaa020c85),       # orr x5, x4, x2, lsl #3
                         (0, 0x8b020083),       # add x3, x4, x2
                         (3, 0xcb420c85)):      # sub x5, x4, x2, lsr #3
            self.assertEqual(use(rd, word), found, hex(word))
        # Each form with the register itself, once in each field that holds one, read or written: the search still ends there.
        for word, registers in ((0x10000006, (6,)),             # adr x6
                                (0xd2801002, (2,)),             # mov x2, #0x80
                                (0xf2a00027, (7,)),             # movk x7, #1, lsl #16
                                (0x91228085, (5, 4)),           # add x5, x4, #0x8a0
                                (0xf1000485, (5, 4)),           # subs x5, x4, #1
                                (0x92400885, (5, 4)),           # and x5, x4, #7
                                (0xd3430c85, (5, 4)),           # ubfx x5, x4, #3, #1
                                (0xb3430c85, (5, 4)),           # bfxil x5, x4, #3, #1
                                (0x2a0103f6, (22, 1)),          # mov w22, w1
                                (0xaa020c85, (5, 4, 2)),        # orr x5, x4, x2, lsl #3
                                (0x8a220c85, (5, 4, 2)),        # bic x5, x4, x2, lsl #3
                                (0x8b020083, (3, 4, 2)),        # add x3, x4, x2
                                (0xeb420c85, (5, 4, 2)),        # subs x5, x4, x2, lsr #3
                                (0xf9400083, (3, 4)),           # ldr x3, [x4]
                                (0xf9000083, (3, 4)),           # str x3, [x4]
                                (0xf8010c85, (5, 4)),           # str x5, [x4, #16]!
                                (0xf8410485, (5, 4)),           # ldr x5, [x4], #16
                                (0xa9415093, (19, 20, 4)),      # ldp x19, x20, [x4, #16]
                                (0xa9015093, (19, 20, 4))):     # stp x19, x20, [x4, #16]
            for rd in registers:
                self.assertNotEqual(use(rd, word), found, (hex(word), rd))
        # Any other form is decoded. csel x3, x4, x2, eq: x2 is a register, and x0 only looks like one. add x3, x4, w2, uxtw: the same with x16.
        self.assertIsNone(use(2, 0x9a820083))
        self.assertEqual(use(0, 0x9a820083), found)
        self.assertIsNone(use(2, 0x8b224083))
        self.assertEqual(use(16, 0x8b224083), found)
        # madd x3, x4, x2, x6: its neighbour with a register in bits 10-14.
        self.assertIsNone(use(6, 0x9b021883))

    def test_step2_instructions_between_adrp_and_use(self):
        # Unrelated instruction touching x2 and imm 0 (register fields are 2, 2, 0, 0 -- none equals 8).
        other = add_imm(2, 2, 0)
        # One and three instructions between ADRP x8 and its ADD / load use: accepted.
        self.accepted((adrp(8, 0), other, add_imm(8, 8, 0x800), RET))
        self.accepted((adrp(8, 0), other, other, other, ldr_uoff(1, 0, 8, 0x800), RET))
        # However far away it stands.
        self.accepted((adrp(8, 0), *(other,) * 40, add_imm(8, 8, 0x800), RET))
        # x8 overwritten between ADRP and use: refused.
        self.refused("takes a page address", (adrp(8, 0), add_imm(8, 2, 0), add_imm(8, 8, 0x800), RET))
        self.refused("takes a page address", (adrp(8, 0), ldr_uoff(3, 8, 2, 0), add_imm(8, 8, 0x800), RET))
        # A branch between ADRP and use (B, B.eq, CBZ, TBZ): every way is followed. Here both lead to the use, and in the second line one leads past it with the page in x8.
        for br in (0x14000001, 0x54000020, 0xB4000020, 0x36000020):
            with self.subTest(branch=hex(br)):
                self.accepted((adrp(8, 0), br, add_imm(8, 8, 0x800), RET))
                self.refused("takes a page address", (adrp(8, 0), br + (1 if br == 0x14000001 else 0x20), add_imm(8, 8, 0x800), RET))
        # A store of x8 (or through x8) between ADRP and use: refused.
        str_val = 0xF9000000 | (2 << 5) | 8          # str x8, [x2]
        str_base = 0xF9000000 | (8 << 5) | 2         # str x2, [x8]
        self.refused("takes a page address", (adrp(8, 0), str_val, add_imm(8, 8, 0x800), RET))
        self.refused(r"\(ADRP \+ store\) writes 8 bytes at 0x1000", (adrp(8, 0), str_base, add_imm(8, 8, 0x800), RET))
        # No use at all (hits RET or end of function): refused.
        self.refused("takes a page address", (adrp(8, 0), RET))
        self.refused("takes a page address", (adrp(8, 0), other, RET))
        self.refused("takes a page address", (adrp(8, 0), other))
        # An immediate whose bits 10-14 equal N (here ldr w0, [x0, #4] has imm12=1) is no mention of x1. It was refused before.
        self.accepted((adrp(1, 0), ldr_uoff(2, 0, 0, 4), ldr_uoff(1, 1, 1, 0x800), RET))
        # So is the 16 of `ldp x29, x30, [sp], #16`: it stands where a third register would, as x2 and x1.
        self.accepted((adrp(1, 0), 0xA8C17BFD, ldr_uoff(1, 0, 1, 0x800), RET))
        self.accepted((adrp(2, 0), 0xA8C17BFD, ldr_uoff(1, 0, 2, 0x800), RET))
        # Each real register of a pair counts: ldp x1, x2, [x3]; ldp x2, x1, [x3]; stp x2, x3, [x1].
        for pair in (0xA9400861, 0xA9400462, 0xA9000C22):
            with self.subTest(pair=hex(pair)):
                self.refused("takes a page address", (adrp(1, 0), pair, ldr_uoff(1, 0, 1, 0x800), RET))
        # All other words stay on the safe side: `ldr x0, [x2, x3]` has 26 in bits 10-14, so for ADRP x26 it is refused.
        self.accepted((adrp(26, 0), 0xF8636840, ldr_uoff(1, 0, 26, 0x800), RET))          # ldr x0, [x2, x3] has the bits of x26 where other instructions have a register.

    def test_registers_that_stand_in_no_field(self):
        """casp x0, x1, x2, x3, [x4] writes x1, and its four places say 2, 4, 31 and 0."""
        for word, rd in ((0x48207C82, 1), (0x48207C82, 3), (0x08207C82, 1),         # casp of x and of w registers
                         (0xF83FD080, 3), (0xF83F9080, 7), (0xD5700000, 1),         # ld64b x0, [x4]; st64b x0, [x4]; mrrs x0, x1, ...
                         (0xD503211F, 17), (0xD503219F, 16), (0xD50320FF, 30)):     # pacia1716, autia1716, xpaclri
            with self.subTest(word=hex(word), rd=rd):
                self.refused("takes a page address", (adrp(rd, 0), word, ldr_uoff(1, 5, rd, 0x800), RET))
        self.accepted((adrp(17, 0), 0xD503201F, ldr_uoff(1, 5, 17, 0x800), RET))      # nop uses none


def bl(src, dst):
    return 0x94000000 | (((dst - src) // 4) & 0x3FFFFFF)


def b_to(src, dst):
    return 0x14000000 | (((dst - src) // 4) & 0x3FFFFFF)


def plt_stub(at, slot, bti=False):
    pc = at + (4 if bti else 0)
    delta = (slot >> 12) - (pc >> 12)
    adrp = 0x90000010 | ((delta & 3) << 29) | (((delta >> 2) & ((1 << 19) - 1)) << 5)
    ldr = 0xF9400211 | (((slot & 0xFFF) // 8) << 10)
    return ((0xD503245F,) if bti else ()) + (adrp, ldr, 0xD61F0220)


def multi_program(funcs, *, relocations=((FREE, RELATIVE, 0, 0),), jmprel=(), extra_sections=(),
                  loads=None, closed=None, extra_chunks=()):
    """Build a moved ELF with multiple named functions: funcs = [(name, at, words, info, sec_idx), ...].
    extra_sections = [(sec_name, addr, size), ...] placed after section 1 (.text)."""
    shstr = bytearray(b"\0.text\0.symtab\0.strtab\0.shstrtab\0")
    extra_sec_offs = []
    for sname, _, _ in extra_sections:
        extra_sec_offs.append(len(shstr))
        shstr += sname.encode() + b"\0"
    strtab = bytearray(b"\0")
    syms = bytearray(24)
    chunks = []
    for name, at, words, info, sec_idx in funcs:
        noff = len(strtab)
        strtab += name.encode() + b"\0"
        raw = struct.pack(f"<{len(words)}I", *words)
        syms += struct.pack("<IBBHQQ", noff, info, 0, sec_idx, at, len(raw))
        chunks.append((at, raw))
    chunks.extend(extra_chunks)
    rela = b"".join(struct.pack("<QQq", at, sym << 32 | what, addend) for at, what, sym, addend in relocations)
    jmp = b"".join(struct.pack("<QQq", at, sym << 32 | what, addend) for at, what, sym, addend in jmprel)
    known = {7: TABLES, 8: len(rela), 9: 24, 6: 0xa00, 3: GOT}
    if jmp:
        known |= {23: TABLES + len(rela), 2: len(jmp), 20: 7}
    dynamic = b"".join(struct.pack("<QQ", t, v) for t, v in known.items()) + bytes(16)
    loads = loads or [(5, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)]
    heads = [struct.pack("<IIQQQQQQ", 1, flags, off, at, at, n, m, align) for flags, at, off, n, m, align in loads]
    heads += [struct.pack("<IIQQQQQQ", 2, 6, ALIGN, DYNAMIC, DYNAMIC, len(dynamic), len(dynamic), 8)]
    heads += [struct.pack("<IIQQQQQQ", shifted.RELRO, 4, at, at, at, n, n, 1) for at, n in closed or ()]
    total = max(ALIGN + SIZE, max((off + n for _, _, off, n, _, _ in loads), default=0))
    data = bytearray(total)
    for at, raw in [(64, b"".join(heads)), (TABLES, rela + jmp), (0xa00, syms), (0xb80, strtab), (0xd00, shstr), (ALIGN, dynamic)] + chunks:
        data[at:at + len(raw)] = raw
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    secs = [
        row(*[0] * 10),
        row(1, 1, 6, TEXT, TEXT, 0x800, 0, 0, 4, 0),            # 1: .text (0x1000..0x1800)
        row(7, 2, 2, 0xa00, 0xa00, len(syms), 3, 1, 8, 24),    # 2: .symtab
        row(15, 3, 2, 0xb80, 0xb80, len(strtab), 0, 0, 1, 0),  # 3: .strtab
        row(23, 3, 0, 0xd00, 0xd00, len(shstr), 0, 0, 1, 0),   # 4: .shstrtab
    ]
    for noff, (_, addr, size) in zip(extra_sec_offs, extra_sections):
        secs.append(row(noff, 1, 6, addr, addr, size, 0, 0, 4, 0))
    data[0:64] = (b"\x7fELF\x02\x01\x01" + bytes(9)
                  + struct.pack("<HHIQQQIHHHHHH", 3, 183, 1, 0, 64, len(data), 0, 64, 56, len(heads), 64, len(secs), 4))
    return bytes(data) + b"".join(secs)


class Calls(unittest.TestCase):
    def test_direct_call_with_and_without_callee(self):
        data = multi_program([
            ("g", TEXT, (ADD, RET), 0x12, 1),
            ("f", TEXT + 0x10, (ADD, bl(TEXT + 0x14, TEXT), RET), 0x12, 1),
        ])
        self.assertEqual(shifted.function(data, "f", callees=("g",)), (TEXT + 0x10, [ADD, bl(TEXT + 0x14, TEXT), RET]))
        self.assertEqual(shifted.File(data).entries(), {TEXT: {"g"}, TEXT + 0x10: {"f"}})
        with self.assertRaisesRegex(ValueError, "calls g, which was not given with --callee. Give --callee g"):
            shifted.function(data, "f")
        # listing.read uses callees=None and returns the file's entry names.
        import tempfile, pathlib
        with tempfile.TemporaryDirectory() as tmp:
            elf = pathlib.Path(tmp) / "m.elf"
            elf.write_bytes(data)
            _, at, ws, names = listing.read(elf, "f")
            self.assertEqual((at, ws), (TEXT + 0x10, [ADD, bl(TEXT + 0x14, TEXT), RET]))
            self.assertEqual(names, {TEXT: {"g"}, TEXT + 0x10: {"f"}})

    def test_transitive_callee_and_aliases(self):
        data = multi_program([
            ("h", TEXT, (ADD, RET), 0x12, 1),
            ("g", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (bl(TEXT + 0x20, TEXT + 0x10), RET), 0x12, 1),
        ])
        self.assertEqual(shifted.function(data, "f", callees=("g", "h"))[0], TEXT + 0x20)
        with self.assertRaisesRegex(ValueError, "calls h, which was not given with --callee"):
            shifted.function(data, "f", callees=("g",))
        aliased = multi_program([
            ("g", TEXT, (ADD, RET), 0x12, 1),
            ("g2", TEXT, (ADD, RET), 0x12, 1),
            ("f", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1),
        ])
        self.assertEqual(shifted.function(aliased, "f", callees=("g",))[0], TEXT + 0x10)
        with self.assertRaisesRegex(ValueError, "which has the names g, g2: give only one of them"):
            shifted.function(aliased, "f", callees=("g", "g2"))

    def test_plt_stubs_refused(self):
        stub_at, slot = TEXT + 0x800, GOT + 0x18
        for bti in (False, True):
            data = multi_program(
                [("f", TEXT, (bl(TEXT, stub_at), RET), 0x12, 1)],
                jmprel=((slot, 1026, 0, 0),),
                extra_chunks=[(stub_at, struct.pack("<" + "I" * len(plt_stub(stub_at, slot, bti)), *plt_stub(stub_at, slot, bti)))],
            )
            with self.subTest(bti=bti), self.assertRaisesRegex(ValueError, r"stub for another library \(@plt\)"):
                shifted.function(data, "f")
        # .plt section stub without JUMP_SLOT relocation, and direct request for a .plt symbol
        plt_sec = multi_program(
            [("f", TEXT, (bl(TEXT, stub_at), RET), 0x12, 1),
             ("ext", stub_at, (ADD, RET), 0x12, 5)],
            extra_sections=[(".plt", stub_at, 0x100)],
        )
        with self.assertRaisesRegex(ValueError, r"stub for another library \(@plt\)"):
            shifted.function(plt_sec, "f", callees=("ext",))
        with self.assertRaisesRegex(ValueError, r"is a linker stub \(.plt\), not a function"):
            shifted.function(plt_sec, "ext")
        # Symbol named foo@plt
        at_plt = multi_program([
            ("f", TEXT, (bl(TEXT, TEXT + 0x20), RET), 0x12, 1),
            ("ext@plt", TEXT + 0x20, (ADD, RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, r"stub for another library \(@plt\)"):
            shifted.function(at_plt, "f")

    def test_unnamed_and_mid_function_calls_refused(self):
        data = multi_program([
            ("g", TEXT, (ADD, ADD, RET), 0x12, 1),
            ("f", TEXT + 0x20, (bl(TEXT + 0x20, TEXT + 0x100), RET), 0x12, 1),
            ("mid", TEXT + 0x30, (bl(TEXT + 0x30, TEXT + 4), RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, "an address without a function name in this file"):
            shifted.function(data, "f", callees=("g",))
        with self.assertRaisesRegex(ValueError, "an address without a function name in this file"):
            shifted.function(data, "mid", callees=("g",))

    def test_indirect_tail_recursion_ifunc_and_end_call_refused(self):
        # blr and br
        for word in (0xD63F0200, 0xD61F0200):
            data = multi_program([("f", TEXT, (word, RET), 0x12, 1)])
            with self.assertRaisesRegex(ValueError, "through a register"):
                shifted.function(data, "f")
        # Tail call to named function
        tail = multi_program([
            ("g", TEXT, (ADD, RET), 0x12, 1),
            ("f", TEXT + 0x10, (ADD, b_to(TEXT + 0x14, TEXT)), 0x12, 1),
        ])
        for callees, why in (((), "which was not given with --callee"), (("h",), "which was not given with --callee")):
            with self.assertRaisesRegex(ValueError, rf"instruction 1 of f leaves the function by a plain branch \(a tail call\) to g, {why}"):
                shifted.function(tail, "f", callees=callees)
        for callees in (("g",), None):
            self.assertEqual(shifted.function(tail, "f", callees=callees)[0], TEXT + 0x10)
        # Into the middle of g, and back to the function that called f
        inside = multi_program([("g", TEXT, (ADD, RET), 0x12, 1), ("f", TEXT + 0x10, (ADD, b_to(TEXT + 0x14, TEXT + 4)), 0x12, 1)])
        with self.assertRaisesRegex(ValueError, r"\(a tail call\) to 0x\w+, an address without a function name"):
            shifted.function(inside, "f", callees=("g",))
        around = multi_program([("g", TEXT, (ADD, b_to(TEXT + 4, TEXT + 0x10)), 0x12, 1), ("f", TEXT + 0x10, (ADD, b_to(TEXT + 0x14, TEXT)), 0x12, 1)])
        with self.assertRaisesRegex(ValueError, r"\(a tail call\) to f, so the function calls itself \(f -> g -> f\)"):
            shifted.function(around, "f", callees=("g", "f"))
        # What g itself may not do is refused, too
        worse = multi_program([("g", TEXT, (0xD63F0200, RET), 0x12, 1), ("f", TEXT + 0x10, (ADD, b_to(TEXT + 0x14, TEXT)), 0x12, 1)])
        with self.assertRaisesRegex(ValueError, "instruction 0 of g calls a function or jumps through a register"):
            shifted.function(worse, "f", callees=("g",))
        # Direct recursion
        rec = multi_program([("f", TEXT, (bl(TEXT, TEXT), RET), 0x12, 1)])
        with self.assertRaisesRegex(ValueError, r"calls itself \(f -> f\)"):
            shifted.function(rec, "f", callees=("f",))
        # Mutual recursion
        mut = multi_program([
            ("g", TEXT, (bl(TEXT, TEXT + 0x10), RET), 0x12, 1),
            ("f", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, r"calls itself \(f -> g -> f\)"):
            shifted.function(mut, "f", callees=("g", "f"))
        # Direct call to GNU_IFUNC chooser
        ifunc = multi_program([
            ("pick", TEXT, (ADD, RET), 0x1a, 1),
            ("f", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, r"chosen by the loader \(GNU_IFUNC\)"):
            shifted.function(ifunc, "f", callees=("pick",))
        # Call to .iplt stub with R_AARCH64_IRELATIVE
        stub_at, slot = TEXT + 0x800, GOT + 0x20
        irel = multi_program(
            [("pick", TEXT + 0x40, (ADD, RET), 0x1a, 1),
             ("f", TEXT, (bl(TEXT, stub_at), RET), 0x12, 1)],
            relocations=((FREE, RELATIVE, 0, 0), (slot, 1032, 0, TEXT + 0x40)),
            extra_sections=[(".iplt", stub_at, 0x100)],
            extra_chunks=[(stub_at, struct.pack("<3I", *plt_stub(stub_at, slot)))],
        )
        with self.assertRaisesRegex(ValueError, r"pick, a function chosen by the loader \(GNU_IFUNC\)"):
            shifted.function(irel, "f")
        # Call as the very last instruction of a function
        last = multi_program([
            ("g", TEXT, (ADD, RET), 0x12, 1),
            ("f", TEXT + 0x10, (ADD, bl(TEXT + 0x14, TEXT)), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, "call at the end of the function"):
            shifted.function(last, "f", callees=("g",))

    def test_callee_must_pass_all_shifted_checks_and_not_overlap(self):
        # Overlapping functions: f=[TEXT, TEXT+12) and g=[TEXT+8, TEXT+16) share TEXT+8
        ov = multi_program([
            ("f", TEXT, (bl(TEXT, TEXT + 8), RET, ADD), 0x12, 1),
            ("g", TEXT + 8, (ADD, RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, "overlap in the file"):
            shifted.function(ov, "f", callees=("g",))
        # Callee in RELRO range
        relro = multi_program(
            [("g", TEXT + 0x800, (ADD, RET), 0x12, 5),
             ("f", TEXT, (bl(TEXT, TEXT + 0x800), RET), 0x12, 1)],
            extra_sections=[(".text2", TEXT + 0x800, 0x100)],
            closed=((TEXT + 0x800, 8),),
        )
        with self.assertRaisesRegex(ValueError, "RELRO"):
            shifted.function(relro, "f", callees=("g",))
        # Callee not in one code section (outside .text end 0x1800)
        out_sec = multi_program([
            ("g", TEXT + 0x800, (ADD, RET), 0x12, 1),
            ("f", TEXT, (bl(TEXT, TEXT + 0x800), RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, "g does not lie in one code section"):
            shifted.function(out_sec, "f", callees=("g",))
        # Callee shares a 65536-byte page with a non-code segment
        page_bad = multi_program(
            [("g", 2 * ALIGN, (ADD, RET), 0x12, 5),
             ("f", TEXT, (bl(TEXT, 2 * ALIGN), RET), 0x12, 1)],
            extra_sections=[(".text2", 2 * ALIGN, 0x100)],
            loads=[(5, 0, 0, 0x2000, 0x2000, 0x1000), (5, 2 * ALIGN, 2 * ALIGN, 0x1000, 0x1000, 0x1000),
                   (4, 2 * ALIGN + 0x2000, 2 * ALIGN + 0x2000, 0x100, 0x100, 0x1000), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)],
        )
        with self.assertRaisesRegex(ValueError, "g shares a page of 65536 bytes"):
            shifted.function(page_bad, "f", callees=("g",))
        # Callee has blr
        bad_callee = multi_program([
            ("g", TEXT, (0xD63F0200, RET), 0x12, 1),
            ("f", TEXT + 0x10, (bl(TEXT + 0x10, TEXT), RET), 0x12, 1),
        ])
        with self.assertRaisesRegex(ValueError, "instruction 0 of g .* through a register"):
            shifted.function(bad_callee, "f", callees=("g",))


if __name__ == "__main__":
    unittest.main()
