# SPDX-License-Identifier: Apache-2.0
"""Tests of the reader for variables, without gcc and Lean."""
import struct
import unittest

from tools.open_door import variables


def read(elf, wanted, codes=()):
    return variables.read(elf, [(*w, None)[:3] for w in wanted], codes)


SHT_NULL, SHT_NOTE, STB_GLOBAL, SHN_ABS, SHN_COMMON = 0, 7, 1, 0xFFF1, 0xFFF2


def build_elf(
    *, e_type=2, e_machine=183, segments=None, extra_sections=(), symbols=(),
    include_symtab=True, include_shstrtab=True, relro=None, add_interp=False,
    add_dynamic=False, data_seg_flags=6, data_filesz=0x200, data_memsz=0x400,
):
    """Minimal AArch64 ELF64 executable in memory for testing `variables.py`."""
    from tools.open_door.shifted import DYNAMIC, INTERP, LOAD, R, RELRO, W, X

    buf = bytearray(0x5000)
    struct.pack_into("<I", buf, 0x1000, 0xD65F03C0)  # ret at 0x60401000
    if segments is None:
        segments = [
            (LOAD, R | X, 0x1000, 0x60401000, 0x60401000, 0x100, 0x100, 0x1000),
            (LOAD, R, 0x2000, 0x60412000, 0x60412000, 0x100, 0x100, 0x1000),
            (LOAD, R | W, 0x3000, 0x60423000, 0x60423000, 0x200, 0x200, 0x1000),
            (LOAD, data_seg_flags, 0x4000, 0x60494000, 0x60494000, data_filesz, data_memsz, 0x1000),
        ]
    else:
        segments = list(segments)
    if relro is not None:
        segments.append((RELRO, R, 0x3000, relro[0], relro[0], relro[1], relro[1], 1))
    if add_interp:
        segments.append((INTERP, R, 0x2000, 0x60412000, 0x60412000, 0x10, 0x10, 1))
    if add_dynamic:
        segments.append((DYNAMIC, R | W, 0x3000, 0x60423000, 0x60423000, 0x20, 0x20, 8))

    strtab, symtab = bytearray(b"\x00"), bytearray(24)
    for name, sym_type, shndx, val, sz in symbols:
        off = len(strtab)
        strtab.extend(name.encode("utf-8") + b"\x00")
        symtab.extend(struct.pack("<IBBHQQ", off, (STB_GLOBAL << 4) | (sym_type & 0xF), 0, shndx, val, sz))

    # 1:.text 2:.rodata 3:.data.rel.ro 4:.data.near(same 64k page as relro) 5:.data 6:.bss 7:.tbss 8:.got 9:.comment 10:.note.abi 11:.custom
    secs = [
        ("", SHT_NULL, 0, 0, 0, 0, 0, 0, 0, 0),
        (".text", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_EXECINSTR, 0x60401000, 0x1000, 0x100, 0, 0, 4, 0),
        (".rodata", variables.SHT_PROGBITS, variables.SHF_ALLOC, 0x60412000, 0x2000, 0x100, 0, 0, 8, 0),
        (".data.rel.ro", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60423000, 0x3000, 0x100, 0, 0, 8, 0),
        (".data.near", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60423100, 0x3100, 0x100, 0, 0, 8, 0),
        (".data", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60494000, 0x4000, 0x200, 0, 0, 8, 0),
        (".bss", variables.SHT_NOBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60494200, 0x4200, 0x200, 0, 0, 8, 0),
        (".tbss", variables.SHT_NOBITS, variables.SHF_ALLOC | variables.SHF_WRITE | variables.SHF_TLS, 0x60494200, 0x4200, 0x100, 0, 0, 8, 0),
        (".got", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60494100, 0x4100, 0x40, 0, 0, 8, 8),
        (".comment", variables.SHT_PROGBITS, 0, 0x60494000, 0x2080, 0x20, 0, 0, 1, 0),
        (".note.abi", SHT_NOTE, variables.SHF_ALLOC, 0x60412080, 0x2080, 0x20, 0, 0, 4, 0),
        (".custom", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60494140, 0x4140, 0x40, 0, 0, 8, 0),
        *extra_sections,
    ]

    def put(blob):
        off = len(buf)
        buf.extend(blob)
        buf.extend(b"\x00" * ((-len(buf)) % 8))
        return off

    str_idx = len(secs)
    secs.append((".strtab", variables.SHT_STRTAB, 0, 0, put(strtab), len(strtab), 0, 0, 1, 0))
    if include_symtab:
        secs.append((".symtab", variables.SHT_SYMTAB, 0, 0, put(symtab), len(symtab), str_idx, 1, 8, 24))
    shstr, offs = bytearray(b"\x00"), []
    for s in secs:
        offs.append(len(shstr))
        shstr.extend(s[0].encode("utf-8") + b"\x00")
    shstr_name = len(shstr)
    shstr.extend(b".shstrtab\x00")
    shstr_off = put(shstr)
    shstrndx = len(secs) if include_shstrtab else 0
    if include_shstrtab:
        offs.append(shstr_name)
        secs.append((".shstrtab", variables.SHT_STRTAB, 0, 0, shstr_off, len(shstr), 0, 0, 1, 0))

    shoff = len(buf)
    for noff, s in zip(offs, secs):
        buf.extend(struct.pack("<IIQQQQIIQQ", noff, *s[1:]))
    buf[0:64] = struct.pack("<16sHHIQQQIHHHHHH", b"\x7fELF\x02\x01\x01" + b"\x00" * 9,
                            e_type, e_machine, 1, 0x60401000, 64, shoff, 0, 64, 56, len(segments), 64, len(secs), shstrndx)
    for i, seg in enumerate(segments):
        struct.pack_into("<IIQQQQQQ", buf, 64 + 56 * i, *seg)
    return bytes(buf)


class Reader(unittest.TestCase):
    """The reader. Each wrong file or request differs in one point from one that is accepted."""

    def test_accepts_data_bss_and_rodata_read_only(self):
        # Catches misreading .data/.bss/.rodata addresses, sizes, sections, or write permissions.
        elf = build_elf(relro=(0x60423000, 0x100), symbols=[
            ("g_data", variables.STT_OBJECT, 5, 0x60494000, 8),
            ("g_bss", variables.STT_OBJECT, 6, 0x60494200, 4),
            ("g_ro", variables.STT_OBJECT, 2, 0x60412000, 8),
        ])
        got = read(elf, [("g_data", True), ("g_bss", None), ("g_ro", False)], [("f", 0x60401000, 4)])
        self.assertEqual([(v.name, v.at, v.size, v.section, v.can_write) for v in got],
                         [("g_data", 0x60494000, 8, ".data", True),
                          ("g_bss", 0x60494200, 4, ".bss", True),
                          ("g_ro", 0x60412000, 8, ".rodata", False)])

    def test_a_segment_with_nothing_in_the_file(self):
        # Only variables that start as 0: the offset of the segment may lie behind the end of the file.
        from tools.open_door.shifted import LOAD, R, W, X
        bss = [("g_bss", variables.STT_OBJECT, 6, 0x60494200, 4)]
        def of(size):
            return build_elf(symbols=bss, segments=[(LOAD, R | X, 0x1000, 0x60401000, 0x60401000, 0x100, 0x100, 0x1000),
                                                    (LOAD, R | W, 0x900000, 0x60494000, 0x60494000, size, 0x400, 0x1000)])
        got, = read(of(0), [("g_bss", True)], [("f", 0x60401000, 4)])
        self.assertEqual((got.at, got.size, got.can_write), (0x60494200, 4, True))
        with self.assertRaisesRegex(ValueError, "don't fit the file"):
            read(of(8), [("g_bss", True)])

    def test_a_page_with_a_segment_that_cannot_be_read(self):
        # Linux gives a whole page the rights of the segment that it maps last.
        from tools.open_door.shifted import LOAD, R, W, X
        first = [(LOAD, R | X, 0x1000, 0x60401000, 0x60401000, 0x100, 0x100, 0x1000), (LOAD, R, 0x2000, 0x60412000, 0x60412000, 0x100, 0x100, 0x1000)]
        def of(rights, at, size):
            return build_elf(symbols=[("g_ro", variables.STT_OBJECT, 2, 0x60412000, 8)], segments=[*first, (LOAD, rights, 0x2800, at, at, size, 0x100, 0x1000)])
        for size in (0, 0x40):
            for rights in (0, X, W):
                with self.subTest(rights=rights, size=size):
                    for at in (0x60412800, 0x6041a800):         # In its page of 4096 bytes, and only in that of 65536
                        with self.assertRaisesRegex(ValueError, "g_ro shares a page of 65536 bytes with a segment that cannot be read"):
                            read(of(rights, at, size), [("g_ro", False)])
                    read(of(rights, 0x60422800, size), [("g_ro", False)])
            read(of(R, 0x60412800, size), [("g_ro", False)])

    def test_the_static_reader_takes_no_moved_file(self):
        with self.assertRaisesRegex(ValueError, "position-independent"):
            variables.StaticFile(build_elf(e_type=3, symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)]))

    def test_refuses_non_static_or_non_aarch64_elf(self):
        # Catches dropping fixed-address static-ELF checks (PIE/ET_DYN, wrong arch, PT_INTERP, PT_DYNAMIC).
        syms = [("x", variables.STT_OBJECT, 6, 0x60494200, 8)]
        for why, elf in [
            ("not a little-endian ELF64", b"not elf" + b"\x00" * 64),
            ("AArch64", build_elf(e_machine=62, symbols=syms)),
            ("PT_INTERP", build_elf(add_interp=True, symbols=syms)),
            ("PT_DYNAMIC", build_elf(add_dynamic=True, symbols=syms)),
        ]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, [("x", True)])

    def test_refuses_bad_load_segments(self):
        # Catches accepting overlapping PT_LOAD, writable+executable W^X segments, or unreadable/unwritable segments.
        from tools.open_door.shifted import LOAD, R, W, X
        syms = [("x", variables.STT_OBJECT, 6, 0x60494200, 8)]
        cases = [
            ("no load segment", build_elf(segments=[(4, R, 0x1000, 0x60401000, 0x60401000, 0x20, 0x20, 4)], symbols=syms), [("x", True)]),
            ("overlap", build_elf(segments=[
                (LOAD, R | X, 0x1000, 0x60401000, 0x60401000, 0x2000, 0x2000, 0x1000),
                (LOAD, R | W, 0x2000, 0x60402000, 0x60402000, 0x1000, 0x1000, 0x1000),
            ], symbols=syms), [("x", True)]),
            ("written and executed", build_elf(data_seg_flags=R | W | X, symbols=syms), [("x", True)]),
            ("without write permission", build_elf(data_seg_flags=R, symbols=syms), [("x", True)]),
            ("cannot be read", build_elf(data_seg_flags=W, symbols=syms), [("x", True)]),
        ]
        for why, elf, wanted in cases:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, wanted)

    def test_refuses_bad_symbols(self):
        # Catches missing .symtab/.shstrtab, missing or duplicate symbols (two `static` vars with same name),
        # size-0 / STT_FUNC / STT_TLS / STT_NOTYPE symbols, and SHN_COMMON / SHN_ABS.
        cases = [
            ("stripped|symbol table", build_elf(include_symtab=False, symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)])),
            ("section name table", build_elf(include_shstrtab=False, symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)])),
            ("no symbol named", build_elf(symbols=[("other", variables.STT_OBJECT, 6, 0x60494200, 8)])),
            ("2 symbols named", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8), ("x", variables.STT_OBJECT, 6, 0x60494208, 8)])),
            ("size 0", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 0)])),
            ("untyped symbol", build_elf(symbols=[("x", variables.STT_NOTYPE, 6, 0x60494200, 8)])),
            ("not a variable", build_elf(symbols=[("x", 2, 1, 0x60401000, 4)])),
            ("thread-local", build_elf(symbols=[("x", variables.STT_TLS, 7, 0x60494200, 8)])),
            ("does not lie in a section", build_elf(symbols=[("x", variables.STT_OBJECT, SHN_COMMON, 8, 8)])),
            ("does not lie in a section", build_elf(symbols=[("x", variables.STT_OBJECT, SHN_ABS, 0x60494200, 8)])),
        ]
        for why, elf in cases:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, [("x", True)])

    def test_refuses_unwritable_or_relro_write(self):
        # Catches allowing a `rw` variable in .rodata, .data.rel.ro, on the same 64 KiB page as PT_GNU_RELRO,
        # or in a .data section without SHF_WRITE.
        for why, elf in [
            ("cannot be written", build_elf(symbols=[("x", variables.STT_OBJECT, 2, 0x60412000, 8)])),
            ("RELRO|read-only after startup", build_elf(relro=(0x60423000, 0x100), symbols=[("x", variables.STT_OBJECT, 3, 0x60423000, 8)])),
            ("RELRO|read-only after startup", build_elf(relro=(0x60423000, 0x100), symbols=[("x", variables.STT_OBJECT, 4, 0x60423100, 8)])),
            ("SHF_WRITE|not writable", build_elf(extra_sections=[
                (".data.ro", variables.SHT_PROGBITS, variables.SHF_ALLOC, 0x60494080, 0x4080, 0x40, 0, 0, 8, 0)],
                symbols=[("x", variables.STT_OBJECT, 12, 0x60494080, 8)])),
        ]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, [("x", True)])

    def test_refuses_bad_sections_bounds_alignment_and_overlaps(self):
        # Catches non-ALLOC/TLS/EXEC/.got/unknown sections, past-filesz PROGBITS, addr 0 or >= 2^54,
        # unaligned scalars, duplicate requests, overlapping variables, and variable-code overlap.
        from tools.open_door.shifted import LOAD, R, W
        cases = [
            ("SHF_ALLOC", build_elf(symbols=[("x", variables.STT_OBJECT, 9, 0x60494000, 8)]), [("x", False)], ()),
            ("thread-local", build_elf(symbols=[("x", variables.STT_OBJECT, 7, 0x60494200, 8)]), [("x", True)], ()),
            ("executable", build_elf(symbols=[("x", variables.STT_OBJECT, 1, 0x60401000, 4)]), [("x", False)], ()),
            ("unsupported type", build_elf(symbols=[("x", variables.STT_OBJECT, 10, 0x60412080, 4)]), [("x", False)], ()),
            ("loader table section", build_elf(symbols=[("x", variables.STT_OBJECT, 8, 0x60494100, 8)]), [("x", True)], ()),
            ("not in .data or .bss", build_elf(symbols=[("x", variables.STT_OBJECT, 11, 0x60494140, 8)]), [("x", True)], ()),
            ("does not fit inside section", build_elf(symbols=[("x", variables.STT_OBJECT, 5, 0x60494200, 8)]), [("x", True)], ()),
            ("beyond the file bytes", build_elf(data_filesz=0x100, data_memsz=0x400, symbols=[("x", variables.STT_OBJECT, 5, 0x60494100, 8)]), [("x", True)], ()),
            ("does not lie in one load segment", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)], segments=[(LOAD, R | W, 0x4000, 0x60494000, 0x60494000, 0x100, 0x100, 0x1000)]), [("x", True)], ()),
            ("begins at address 0", build_elf(symbols=[("x", variables.STT_OBJECT, 5, 0, 8)]), [("x", True)], ()),
            ("not aligned", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494204, 8)]), [("x", True)], ()),
            ("named twice", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)]), [("x", True), ("x", True)], ()),
            ("overlap", build_elf(symbols=[("a", variables.STT_OBJECT, 6, 0x60494200, 8), ("b", variables.STT_OBJECT, 6, 0x60494204, 4)]), [("a", True), ("b", True)], ()),
            ("shares bytes with the code", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)]), [("x", True)], [("f", 0x60494200, 2)]),
        ]
        for why, elf, wanted, codes in cases:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, wanted, codes)

    def test_what_check_rests_on(self):
        # `check` asks without saying whether the variable is written, and the judge gets `can_write`. Each case is a place that the program can't be sure to write.
        from tools.open_door.shifted import LOAD, R, W, X
        code = (LOAD, R | X, 0x1000, 0x60401000, 0x60401000, 0x100, 0x100, 0x1000)
        wide = [code, (LOAD, R | W, 0x3000, 0x60423000, 0x60423000, 0x200, 0x1e * 0x1000, 0x1000)]
        far = [(".bss.far", variables.SHT_NOBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x6042ff00, 0x3200, 0x200, 0, 0, 8, 0)]
        tight = [code, (LOAD, R | W, 0x4000, 0x60494000, 0x60494000, 0x200, 0x400, 0x1000), (LOAD, R, 0x4400, 0x6049f400, 0x6049f400, 0x100, 0x100, 0x1000)]
        cases = [
            ("same small page as RELRO", False, "RELRO", build_elf(relro=(0x60423000, 0x100), symbols=[("x", variables.STT_OBJECT, 4, 0x60423100, 8)])),
            ("last bytes of the 64 KiB page of RELRO", False, "RELRO", build_elf(relro=(0x60423000, 0x100), segments=wide, extra_sections=far, symbols=[("x", variables.STT_OBJECT, 12, 0x6042fff8, 8)])),
            ("first bytes behind this page", True, None, build_elf(relro=(0x60423000, 0x100), segments=wide, extra_sections=far, symbols=[("x", variables.STT_OBJECT, 12, 0x60430000, 8)])),
            ("RELRO without a size", False, "RELRO", build_elf(relro=(0x60494200, 0), symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)])),
            ("another segment on the 64 KiB page", False, "another segment", build_elf(segments=tight, symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8)])),
        ]
        for name, can, why, elf in cases:
            with self.subTest(name=name):
                self.assertIs(read(elf, [("x", None)])[0].can_write, can)
                if can:
                    read(elf, [("x", True)])
                else:
                    with self.assertRaisesRegex(ValueError, why):
                        read(elf, [("x", True)])

    def test_refuses_the_end_of_memory_the_loader_table_and_code_that_ends_inside(self):
        at = 0x60494200
        plain = build_elf(symbols=[("x", variables.STT_OBJECT, 6, at, 8)])
        table = [(".got.plt", variables.SHT_PROGBITS, variables.SHF_ALLOC | variables.SHF_WRITE, 0x60494180, 0x4180, 0x40, 0, 0, 8, 8)]
        for why, elf, codes in [
            (r"ends above 2\^54", build_elf(symbols=[("x", variables.STT_OBJECT, 6, 2**54 - 4, 8)]), ()),
            ("loader table section", build_elf(extra_sections=table, symbols=[("x", variables.STT_OBJECT, 12, 0x60494180, 8)]), ()),
            ("shares bytes with the code", plain, [("f", at - 8, 3)]),
            ("shares bytes with the code", plain, [("f", at + 4, 3)]),
        ]:
            with self.subTest(why=why), self.assertRaisesRegex(ValueError, why):
                read(elf, [("x", None)], codes)
        read(plain, [("x", None)], [("before", at - 8, 2), ("behind", at + 8, 2)])

    def test_lines_need_an_answer_for_each_variable(self):
        found = read(build_elf(symbols=[("a", variables.STT_OBJECT, 6, 0x60494200, 8), ("b", variables.STT_OBJECT, 6, 0x60494208, 8)]), [("a", None), ("b", None)])
        said = variables.lines(found, [True, False])
        self.assertTrue(said[1].endswith("may change") and said[2].endswith("only read"))
        with self.assertRaises(ValueError):
            variables.lines(found, [True])

    def test_two_of_one_name(self):
        # Two C files can each have a `static int count`. The address chooses, and an address where none stands is refused.
        elf = build_elf(symbols=[("x", variables.STT_OBJECT, 6, 0x60494200, 8), ("x", variables.STT_OBJECT, 6, 0x60494208, 8)])
        self.assertEqual([v.at for v in read(elf, [("x", True, 0x60494208)])], [0x60494208])
        self.assertEqual([v.at for v in read(elf, [("x", True, 0x60494208), ("x", False, 0x60494200)])], [0x60494208, 0x60494200])
        with self.assertRaisesRegex(ValueError, "no symbol named x stands at 0x60494204. The file has it at 0x60494200, 0x60494208"):
            read(elf, [("x", True, 0x60494204)])

    def test_asked(self):
        self.assertEqual(variables.asked("count"), ("count", None, None))
        self.assertEqual(variables.asked("count.0=0x60494208"), ("count.0", None, 0x60494208))
        for bad in ("", "=8", "1count", "count=", "count=x", "count:rw", "a b", "count=0x10:", "count=0x10:x", "count=010", "count=\u0663"):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, "write NAME"):
                variables.asked(bad)

    def test_lines(self):
        elf = build_elf(symbols=[("a", variables.STT_OBJECT, 6, 0x60494200, 8), ("b", variables.STT_OBJECT, 5, 0x60494000, 1)])
        got = "\n".join(variables.lines(read(elf, [("a", None), ("b", None)]), [True, False]))
        for part in ("a at 0x60494200, 8 bytes, .bss, may change", "b at 0x60494000, 1 byte, .data, only read", "interrupted is not covered", "when the program starts"):
            self.assertIn(part, got)
        self.assertEqual(variables.lines([], []), [])


if __name__ == "__main__":
    unittest.main()
