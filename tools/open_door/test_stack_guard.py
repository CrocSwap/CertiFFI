# SPDX-License-Identifier: Apache-2.0
"""Tests of stack_guard.py and stack-guard handling in shifted.py, listing.py, paths.py, and check.py (without Lean)."""
import contextlib
import io
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock

from . import check, listing, paths, shifted, stack_guard, test_shifted, tricks_guard
from .test_check import without_lean

ADD, RET = test_shifted.ADD, test_shifted.RET
TEXT, DATA, SIZE, ALIGN = test_shifted.TEXT, test_shifted.DATA, test_shifted.SIZE, test_shifted.ALIGN
TABLES, DYNAMIC, GOT, FREE = test_shifted.TABLES, test_shifted.DYNAMIC, test_shifted.GOT, test_shifted.FREE
RELATIVE, COPY, GLOB_DAT, JUMP_SLOT = 1027, 1024, 1025, 1026
SLOT = DATA + 0x820                                 # 8-byte aligned GOT slot outside PLTGOT (DATA+0x800..0x818)
FAIL_SLOT = DATA + 0x828
STUB = TEXT + 0x700
PAGE_DELTA = (SLOT - TEXT) >> 12


def setUpModule():
    without_lean()
    """The tests here are about check.py with the claim CertifiedGuarded open. Not every version opens it: `claimsOpen` in judge.lean."""
    patch = mock.patch.object(check, "claims_open", return_value={"CertifiedGuarded"})
    patch.start()
    unittest.addModuleCleanup(patch.stop)


def load_slot(at=SLOT, size=3, rt=1, rn=1, pc=TEXT):
    """ADRP x{rn}, page(at); LDR (width 1<<size) from [x{rn}, #(at & 0xfff)]."""
    delta = (at >> 12) - (pc >> 12)
    return (test_shifted.adrp(rn, delta), test_shifted.ldr_uoff(size, rt, rn, at & 0xfff))


def add_slot(at=SLOT, rt=1, rn=1, pc=TEXT):
    """ADRP x{rn}, page(at); ADD x{rt}, x{rn}, #(at & 0xfff)."""
    delta = (at >> 12) - (pc >> 12)
    return (test_shifted.adrp(rn, delta), test_shifted.add_imm(rt, rn, at & 0xfff))


def guarded_program(funcs=None, *, relocations=None, jmprel=None, relr=(), dyn_syms=None,
                    without=(), change=None, extra_tags=(), loads=None, stub_bti=False, include_stub=True, closed=(), objects=()):
    """Build a movable AArch64 ELF with dynamic symbols, relocations, and optional __stack_chk_fail PLT stub.
    Default dynamic symbol table: 0='', 1='__stack_chk_guard', 2='__stack_chk_fail', 3='other_sym'."""
    if funcs is None:
        funcs = [("f", TEXT, (*load_slot(SLOT, 3, 1, 1, TEXT), RET), 0x12, 1)]
    if dyn_syms is None:
        dyn_syms = [
            ("__stack_chk_guard", 0x11, 8),
            ("__stack_chk_fail", 0x12, 0),
            ("other_sym", 0x11, 8),
        ]
    if relocations is None:
        relocations = ((SLOT, GLOB_DAT, 1, 0),)
    if jmprel is None:
        jmprel = ((FAIL_SLOT, JUMP_SLOT, 2, 0),) if include_stub else ()

    # Dynamic symbol table & string table (in first load segment at 0x200 / 0x300)
    dynstr = bytearray(b"\0")
    dynsym = bytearray(24)
    for sname, sinfo, ssize in dyn_syms:
        off = len(dynstr)
        dynstr += sname.encode() + b"\0"
        dynsym += struct.pack("<IBBHQQ", off, sinfo, 0, 0, 0, ssize)

    # Regular symbol table & string table for functions (at 0xa00 / 0xb80)
    shstr = bytearray(b"\0.text\0.symtab\0.strtab\0.shstrtab\0" + (b".bss\0" if objects else b""))
    strtab = bytearray(b"\0")
    syms = bytearray(24)
    chunks = []
    for name, at, words, info, sec_idx in funcs:
        noff = len(strtab)
        strtab += name.encode() + b"\0"
        raw = struct.pack(f"<{len(words)}I", *words)
        syms += struct.pack("<IBBHQQ", noff, info, 0, sec_idx, at, len(raw))
        chunks.append((at, raw))
    for name, at, size in objects:
        syms += struct.pack("<IBBHQQ", len(strtab), 0x11, 0, 5, at, size)
        strtab += name.encode() + b"\0"
    if include_stub:
        stub_words = test_shifted.plt_stub(STUB, FAIL_SLOT, bti=stub_bti)
        chunks.append((STUB, struct.pack(f"<{len(stub_words)}I", *stub_words)))

    rela = b"".join(struct.pack("<QQq", at, sym << 32 | what, addend) for at, what, sym, addend in relocations)
    jmp = b"".join(struct.pack("<QQq", at, sym << 32 | what, addend) for at, what, sym, addend in jmprel)
    short = struct.pack(f"<{len(relr)}Q", *relr)

    known = {
        7: TABLES, 8: len(rela), 9: 24,
        6: 0x200, 5: 0x300, 10: len(dynstr), 11: 24,
        3: GOT,
    }
    if jmp:
        known |= {23: TABLES + len(rela), 2: len(jmp), 20: 7}
    if short:
        known |= {36: TABLES + len(rela) + len(jmp), 35: len(short), 37: 8}
    for k in without:
        known.pop(k, None)
    if change:
        known |= change
    dynamic = b"".join(struct.pack("<QQ", t, v) for t, v in (*known.items(), *extra_tags)) + bytes(16)

    loads = loads or [(5, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)]
    heads = [struct.pack("<IIQQQQQQ", 1, flags, off, at, at, n, m, align) for flags, at, off, n, m, align in loads]
    heads += [struct.pack("<IIQQQQQQ", 2, 6, ALIGN, DYNAMIC, DYNAMIC, len(dynamic), len(dynamic), 8)]
    heads += [struct.pack("<IIQQQQQQ", shifted.RELRO, 4, at, at, at, n, n, 1) for at, n in closed]
    total = max(ALIGN + SIZE, max((off + n for _, _, off, n, _, _ in loads), default=0))
    data = bytearray(total)
    for at, raw in [(64, b"".join(heads)), (0x200, dynsym), (0x300, dynstr),
                    (TABLES, rela + jmp + short), (0xa00, syms), (0xb80, strtab), (0xd00, shstr),
                    (ALIGN, dynamic)] + chunks:
        data[at:at + len(raw)] = raw
    row = lambda *x: struct.pack("<IIQQQQIIQQ", *x)
    secs = [
        row(*[0] * 10),
        row(1, 1, 6, TEXT, TEXT, 0x800, 0, 0, 4, 0),            # 1: .text
        row(7, 2, 2, 0xa00, 0xa00, len(syms), 3, 1, 8, 24),    # 2: .symtab
        row(15, 3, 2, 0xb80, 0xb80, len(strtab), 0, 0, 1, 0),  # 3: .strtab
        row(23, 3, 0, 0xd00, 0xd00, len(shstr), 0, 0, 1, 0),   # 4: .shstrtab
    ]
    if objects:                                                 # 5: .bss
        low, high = min(at for _, at, _ in objects), max(at + n for _, at, n in objects)
        secs.append(row(33, 8, 3, low, 0, high - low, 0, 0, 8, 0))
    data[0:64] = (b"\x7fELF\x02\x01\x01" + bytes(9)
                  + struct.pack("<HHIQQQIHHHHHH", 3, 183, 1, 0, 64, len(data), 0, 64, 56, len(heads), 64, len(secs), 4))
    return bytes(data) + b"".join(secs)


class StackGuardTests(unittest.TestCase):
    def refused_slot(self, why, data):
        with self.assertRaisesRegex(ValueError, why) as stop:
            stack_guard.slot(shifted.File(data))
        return str(stop.exception)

    def refused_fn(self, why, data, name="f", callees=()):
        with self.assertRaisesRegex(ValueError, why) as stop:
            shifted.function(data, name, callees=callees)
        return str(stop.exception)

    def test_valid_guard_and_fail_stub_accepted(self):
        words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        data = guarded_program([("f", TEXT, words, 0x12, 1)])
        file = shifted.File(data)
        self.assertEqual(stack_guard.slot(file), SLOT)
        self.assertEqual(shifted.function(data, "f"), (TEXT, list(words)))
        self.assertEqual(stack_guard.used(file, TEXT, words, shifted._find_adrp_use), SLOT)
        self.assertEqual(stack_guard.names(file, TEXT, words), {STUB: {"__stack_chk_fail"}})
        # BTI c at the start of the PLT stub works too.
        bti_data = guarded_program([("f", TEXT, words, 0x12, 1)], stub_bti=True)
        self.assertEqual(shifted.function(bti_data, "f"), (TEXT, list(words)))
        self.assertEqual(stack_guard.names(shifted.File(bti_data), TEXT, words), {STUB: {"__stack_chk_fail"}})
        # A guarded caller may call an unguarded callee.
        call_words = (*load_slot(SLOT, 3, 1, 1, TEXT + 0x10), test_shifted.bl(TEXT + 0x18, TEXT), RET)
        both = guarded_program([("g", TEXT, (ADD, RET), 0x12, 1), ("f", TEXT + 0x10, call_words, 0x12, 1)])
        self.assertEqual(shifted.function(both, "f", callees=("g",)), (TEXT + 0x10, list(call_words)))
        self.assertIsNone(stack_guard.used(shifted.File(both), TEXT, (ADD, RET), shifted._find_adrp_use))

    def test_refuses_another_symbol(self):
        # Only another symbol (other_sym) at the accessed slot:
        data = guarded_program(relocations=((SLOT, GLOB_DAT, 3, 0),))
        self.assertIsNone(stack_guard.slot(shifted.File(data)))
        self.refused_fn(r"other_sym.*__stack_chk_guard", data)
        # Even when __stack_chk_guard exists at another slot, reading other_sym's slot is refused:
        both = guarded_program([("f", TEXT, (*load_slot(SLOT + 0x10, 3, 1, 1, TEXT), RET), 0x12, 1)],
                               relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT + 0x10, GLOB_DAT, 3, 0)))
        self.refused_fn(r"other_sym.*__stack_chk_guard", both)

    def test_refuses_copy_relocation(self):
        data = guarded_program(relocations=((SLOT, COPY, 1, 0),))
        self.refused_slot(r"COPY \(1024\).*GLOB_DAT \(1025\)", data)
        self.refused_fn(r"COPY \(1024\).*GLOB_DAT \(1025\)", data)
        # A COPY relocation for another symbol at the accessed address is also refused by name:
        other_copy = guarded_program(relocations=((SLOT, COPY, 3, 0),))
        self.refused_fn(r"COPY relocation \(1024\).*other_sym", other_copy)
        # Another non-GLOB_DAT relocation type (ABS64 = 257) for __stack_chk_guard:
        abs64 = guarded_program(relocations=((SLOT, 257, 1, 0),))
        self.refused_slot(r"type 257.*GLOB_DAT \(1025\)", abs64)

    def test_refuses_nonzero_addend(self):
        for addend, pat in ((8, r"addend \+8, not 0"), (-8, r"addend -8, not 0")):
            with self.subTest(addend=addend):
                data = guarded_program(relocations=((SLOT, GLOB_DAT, 1, addend),))
                self.refused_slot(pat, data)
                self.refused_fn(pat, data)

    def test_refuses_two_relocations_at_the_slot(self):
        cases = [
            ("two guard GLOB_DAT", ((SLOT, GLOB_DAT, 1, 0), (SLOT, GLOB_DAT, 1, 0)), r"2 relocations for __stack_chk_guard"),
            ("guard + RELATIVE at slot", ((SLOT, GLOB_DAT, 1, 0), (SLOT, RELATIVE, 0, 0)), r"2 relocations at the place"),
            ("guard + other GLOB_DAT at slot", ((SLOT, GLOB_DAT, 1, 0), (SLOT, GLOB_DAT, 3, 0)), r"2 relocations at the place"),
            ("guard + NONE (size 0) at slot", ((SLOT, GLOB_DAT, 1, 0), (SLOT, 0, 0, 0)), r"2 relocations at the place"),
            ("two guard slots", ((SLOT, GLOB_DAT, 1, 0), (SLOT + 0x10, GLOB_DAT, 1, 0)), r"2 places for the address of __stack_chk_guard"),
        ]
        for label, relocs, pat in cases:
            with self.subTest(label=label):
                data = guarded_program(relocations=relocs)
                self.refused_slot(pat, data)
                self.refused_fn(pat, data)

    def test_refuses_second_write_over_the_slot(self):
        cases = [
            ("RELATIVE overlapping high half", dict(relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT + 4, RELATIVE, 0, 0))), r"writes more than once"),
            ("RELATIVE overlapping low half", dict(relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT - 4, RELATIVE, 0, 0))), r"writes more than once"),
            ("RELR at slot", dict(relocations=((SLOT, GLOB_DAT, 1, 0),), relr=(SLOT,)), r"writes more than once"),
            ("PLTGOT covers slot", dict(relocations=((GOT + 8, GLOB_DAT, 1, 0),),
                                        funcs=[("f", TEXT, (*load_slot(GOT + 8, 3, 1, 1, TEXT), RET), 0x12, 1)]), r"writes more than once"),
            ("TLSDESC_GOT covers slot", dict(relocations=((SLOT, GLOB_DAT, 1, 0),), extra_tags=((0x6ffffef7, SLOT),)), r"writes more than once"),
            ("NONE (size 0) overlapping inside slot", dict(relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT + 4, 0, 0, 0))), r"another relocation overlaps"),
        ]
        for label, kw, pat in cases:
            with self.subTest(label=label):
                data = guarded_program(**kw)
                self.refused_slot(pat, data)
                self.refused_fn(pat, data)

    def test_refuses_file_without_symbols(self):
        for drop in ((6,), (5,), (5, 6)):
            with self.subTest(without=drop):
                data = guarded_program(without=drop, include_stub=False)
                self.refused_slot("no table of symbols for the loader", data)
                self.refused_fn("no table of symbols for the loader", data)
        bad_syment = guarded_program(change={11: 16}, include_stub=False)
        self.refused_slot("entry size 16, not 24", bad_syment)
        self.refused_fn("entry size 16, not 24", bad_syment)

    def test_refuses_bad_slot_alignment_zero_and_unreadable(self):
        unaligned = guarded_program([("f", TEXT, (*load_slot(SLOT + 4, 2, 1, 1, TEXT), RET), 0x12, 1)],
                                    relocations=((SLOT + 4, GLOB_DAT, 1, 0),))
        self.refused_slot("not a multiple of 8", unaligned)
        at_zero = guarded_program(relocations=((0, GLOB_DAT, 1, 0),),
                                  loads=[(6, 0, 0, 0x2000, 0x2000, ALIGN), (6, DATA, ALIGN, SIZE, SIZE, ALIGN)],
                                  include_stub=False)
        self.refused_slot("at address 0", at_zero)
        write_only = guarded_program(loads=[(5, 0, 0, 0x2000, 0x2000, ALIGN), (2, DATA, ALIGN, SIZE, SIZE, ALIGN)])
        self.refused_slot("not in a readable load segment", write_only)

    def test_refuses_adrp_add_for_slot(self):
        data = guarded_program([("f", TEXT, (*add_slot(SLOT, 1, 1, TEXT), RET), 0x12, 1)])
        self.refused_fn(r"ADRP \+ ADD.*8-byte load", data)

    def test_refuses_non_8_byte_load_of_slot(self):
        for size, width in ((0, 1), (1, 2), (2, 4)):
            with self.subTest(width=width):
                data = guarded_program([("f", TEXT, (*load_slot(SLOT, size, 1, 1, TEXT), RET), 0x12, 1)])
                self.refused_fn(rf"loads {width} bytes.*8-byte load of the whole slot", data)
        # 4-byte load at SLOT + 4 (upper half of slot):
        hi = guarded_program([("f", TEXT, (*load_slot(SLOT + 4, 2, 1, 1, TEXT), RET), 0x12, 1)])
        self.refused_fn(r"loads 4 bytes.*8-byte load of the whole slot", hi)

    def test_refuses_the_slot_in_a_vector_register(self):
        words = (load_slot(SLOT, 3, 1, 1, TEXT)[0], test_shifted.ldr_vec(3, 1, 1, SLOT & 0xfff), RET)
        self.refused_fn("loads the stack guard slot .* into a vector register", guarded_program([("f", TEXT, words, 0x12, 1)]))

    def test_called_function_with_guard_accepted_at_any_depth(self):
        # Plain outer calls guarded callee g (reads slot + calls __stack_chk_fail at end):
        g_words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        f_words = (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET)
        plain_outer = guarded_program([("g", TEXT, g_words, 0x12, 1), ("f", TEXT + 0x20, f_words, 0x12, 1)])
        self.assertEqual(shifted.function(plain_outer, "f", callees=("g",)), (TEXT + 0x20, list(f_words)))
        # Guarded outer calls guarded callee g:
        fg_words = (*load_slot(SLOT, 3, 1, 1, TEXT + 0x20), test_shifted.bl(TEXT + 0x28, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 0x34, STUB))
        both_guarded = guarded_program([("g", TEXT, g_words, 0x12, 1), ("f", TEXT + 0x20, fg_words, 0x12, 1)])
        self.assertEqual(shifted.function(both_guarded, "f", callees=("g",)), (TEXT + 0x20, list(fg_words)))
        # Depth 2: outer -> mid -> leaf_g (only leaf_g uses guard):
        mid_words = (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET)
        top_words = (ADD, test_shifted.bl(TEXT + 0x44, TEXT + 0x20), RET)
        deep = guarded_program([
            ("leaf_g", TEXT, g_words, 0x12, 1),
            ("mid", TEXT + 0x20, mid_words, 0x12, 1),
            ("top", TEXT + 0x40, top_words, 0x12, 1),
        ])
        self.assertEqual(shifted.function(deep, "top", callees=("mid", "leaf_g")), (TEXT + 0x40, list(top_words)))

    def test_refuses_called_function_misusing_guard_slot(self):
        # Callee takes address of slot by ADRP + ADD:
        g_add = guarded_program([
            ("g", TEXT, (*add_slot(SLOT, 1, 1, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET), 0x12, 1),
        ])
        self.refused_fn(r"instruction 0 of g takes the address.*ADRP \+ ADD", g_add, "f", callees=("g",))
        # Callee loads 4 bytes of the guard slot:
        g_ldr4 = guarded_program([
            ("g", TEXT, (*load_slot(SLOT, 2, 1, 1, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET), 0x12, 1),
        ])
        self.refused_fn(r"instruction 0 of g loads 4 bytes.*8-byte load of the whole slot", g_ldr4, "f", callees=("g",))
        # Callee loads 4 bytes at SLOT + 4:
        g_hi4 = guarded_program([
            ("g", TEXT, (*load_slot(SLOT + 4, 2, 1, 1, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET), 0x12, 1),
        ])
        self.refused_fn(r"instruction 0 of g loads 4 bytes.*8-byte load of the whole slot", g_hi4, "f", callees=("g",))
        # Callee accesses another symbol's slot:
        g_other = guarded_program([
            ("g", TEXT, (*load_slot(SLOT + 0x10, 3, 1, 1, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (ADD, test_shifted.bl(TEXT + 0x24, TEXT), RET), 0x12, 1),
        ], relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT + 0x10, GLOB_DAT, 3, 0)))
        self.refused_fn(r"instruction 0 of g accesses the relocation.*other_sym", g_other, "f", callees=("g",))
        # Two relocations for __stack_chk_guard with outer + callee each reading one:
        two_slots = guarded_program([
            ("g", TEXT, (*load_slot(SLOT + 0x10, 3, 1, 1, TEXT), RET), 0x12, 1),
            ("f", TEXT + 0x20, (*load_slot(SLOT, 3, 1, 1, TEXT + 0x20), test_shifted.bl(TEXT + 0x28, TEXT), RET), 0x12, 1),
        ], relocations=((SLOT, GLOB_DAT, 1, 0), (SLOT + 0x10, GLOB_DAT, 1, 0)))
        self.refused_fn(r"2 places for the address of __stack_chk_guard", two_slots, "f", callees=("g",))

    def test_refuses_stack_chk_fail_as_callee(self):
        words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        data = guarded_program([("f", TEXT, words, 0x12, 1)])
        self.refused_fn(r"__stack_chk_fail cannot be given with --callee", data, "f", callees=("__stack_chk_fail",))
        with tempfile.TemporaryDirectory() as tmp:
            elf = Path(tmp) / "g.elf"
            elf.write_bytes(data)
            with self.assertRaises(SystemExit) as stop:
                paths.reached(elf, "f", ["__stack_chk_fail"])
            self.assertIn("__stack_chk_fail cannot be given with --callee", str(stop.exception))
            with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f",
                                                 "--callee", "__stack_chk_fail", "--dir", tmp]):
                with self.assertRaises(SystemExit) as stop:
                    check.main()
            self.assertIn("__stack_chk_fail cannot be given with --callee", str(stop.exception))

    def test_check_and_paths_for_guarded_callees_and_plain_outer(self):
        g_words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        fg_words = (*load_slot(SLOT, 3, 1, 1, TEXT + 0x20), test_shifted.bl(TEXT + 0x28, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 0x34, STUB))
        fp_words = (ADD, test_shifted.bl(TEXT + 0x44, TEXT), RET)
        data = guarded_program([
            ("inner", TEXT, g_words, 0x12, 1),
            ("outer", TEXT + 0x20, fg_words, 0x12, 1),
            ("outer_plain", TEXT + 0x40, fp_words, 0x12, 1),
        ])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elf = root / "pair.elf"
            elf.write_bytes(data)
            # paths on outer_plain --callee inner without --never __stack_chk_fail is refused (naming inner):
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "outer_plain", "--callee", "inner", "--out", tmp]):
                with self.assertRaises(SystemExit) as stop:
                    paths.main()
            self.assertIn("inner, instruction 4: a call of __stack_chk_fail", str(stop.exception))
            # paths on outer_plain --callee inner --never __stack_chk_fail names CertifiedGuarded:
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "outer_plain", "--callee", "inner",
                                                 "--never", "__stack_chk_fail", "--out", tmp]),                  contextlib.redirect_stdout(out):
                paths.main()
            self.assertIn("CertifiedGuarded", out.getvalue())
            self.assertIn("a called function uses a stack guard", out.getvalue())
            self.assertIn(f"{SLOT:#x}", out.getvalue())

            # Prepare dummy Lean files for mocked check.main runs
            folder = root / "OpenDoor"
            for fn in ("inner", "outer", "outer_plain"):
                (folder / fn).mkdir(parents=True, exist_ok=True)
                (folder / f"{fn}.lean").write_text(listing.describe(elf, fn)[1], encoding="utf-8")
                for part in check.PARTS:
                    (folder / fn / f"{part}.lean").write_text(f"-- {part}\n", encoding="utf-8")

            def run_pair(outer_fn, signs=False):
                answer = {
                    "guard": {"signs": signs},
                    "claim": check.CLAIMS + "Memory.CertifiedGuarded",
                    "statement": "S", "example": "E", "definitions": [],
                    "callees": [{"theorem": "OpenDoor.inner.result", "claim": check.CLAIMS + "Memory.CertifiedGuarded",
                                 "signs": signs, "statement": "CS", "shown_by": "certified", "left_out": []}],
                    "axioms": ["propext"], "replayed": 1, "shown_by": "certified",
                }
                def fake(command, _folder, file, *more):
                    if "--deps-json" in more:
                        return 0, json.dumps({"imports": [{"result": {"imports": []}, "errors": []}]})
                    if file == check.JUDGE:
                        return 0, json.dumps(answer)
                    return 0, ""
                out = io.StringIO()
                with mock.patch.object(check, "run", side_effect=fake) as mrun,                      mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", outer_fn,
                                                     "--callee", "inner", "--never", "__stack_chk_fail",
                                                     "--dir", tmp, "--lean", "lean"]),                      contextlib.redirect_stdout(out):
                    code = check.main()
                return code, out.getvalue(), mrun.call_args.args

            # Both outer and inner have guard:
            code, said, args = run_pair("outer")
            self.assertEqual(code, 0)
            self.assertIn(f"guard:{SLOT}", args)
            self.assertIn("guard-reads:outer,inner", args)
            self.assertIn("callee-reaches:inner:", args)
            self.assertIn("STACK GUARD. outer and inner read the stack guard.", said)
            self.assertIn("The function calls __stack_chk_fail at instruction 5. Its code was not compared.", said)
            self.assertIn("The callee inner calls __stack_chk_fail at instruction 4. Its code was not compared.", said)
            self.assertIn(f"The code of inner takes addresses in the program file (instruction 0). No data bytes were compared. Of the place at {SLOT:#x}", said)

            # Plain outer calls guarded inner:
            code_p, said_p, args_p = run_pair("outer_plain")
            self.assertEqual(code_p, 0)
            self.assertIn(f"guard:{SLOT}", args_p)
            self.assertIn("guard-reads:inner", args_p)
            self.assertIn("callee-reaches:inner:", args_p)
            self.assertIn("STACK GUARD. inner reads the stack guard.", said_p)
            self.assertNotIn("outer_plain reads the stack guard", said_p)
            self.assertIn("before outer_plain is called", said_p)
            self.assertIn("The callee inner calls __stack_chk_fail at instruction 4. Its code was not compared.", said_p)
            self.assertIn(f"The code of inner takes addresses in the program file (instruction 0). No data bytes were compared. Of the place at {SLOT:#x}", said_p)

    def test_listing_and_paths_name_certified_guarded_only_for_guarded_functions(self):
        guarded_words = (*load_slot(SLOT, 3, 1, 1, TEXT + 0x10), 0xB4000040, RET, test_shifted.bl(TEXT + 0x20, STUB))
        data = guarded_program([
            ("plain", TEXT, (ADD, RET), 0x12, 1),
            ("guard_fn", TEXT + 0x10, guarded_words, 0x12, 1),
        ])
        with tempfile.TemporaryDirectory() as tmp:
            elf = Path(tmp) / "g.elf"
            elf.write_bytes(data)
            # listing on guard_fn names CertifiedGuarded
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "guard_fn", "--out", tmp]), \
                 contextlib.redirect_stdout(out):
                self.assertEqual(listing.main(), 0)
            self.assertIn("CertifiedGuarded", out.getvalue())
            self.assertIn(f"{SLOT:#x}", out.getvalue())
            # listing on plain names shifted.HOW, not CertifiedGuarded
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "plain", "--out", tmp]), \
                 contextlib.redirect_stdout(out):
                self.assertEqual(listing.main(), 0)
            self.assertIn(shifted.HOW, out.getvalue())
            self.assertNotIn("CertifiedGuarded", out.getvalue())
            # paths with --callee on a guarded caller without --never __stack_chk_fail is refused
            call_words = (*load_slot(SLOT, 3, 1, 1, TEXT + 0x10), test_shifted.bl(TEXT + 0x18, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 0x24, STUB))
            call_elf = Path(tmp) / "gc.elf"
            call_elf.write_bytes(guarded_program([("plain", TEXT, (ADD, RET), 0x12, 1), ("caller", TEXT + 0x10, call_words, 0x12, 1)]))
            with mock.patch.object(sys, "argv", ["x", "--elf", str(call_elf), "--function", "caller", "--callee", "plain", "--out", tmp]):
                with self.assertRaises(SystemExit) as stop:
                    paths.main()
            self.assertIn("Add --never __stack_chk_fail", str(stop.exception))
            # paths on guard_fn with --never __stack_chk_fail names CertifiedGuarded
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "guard_fn", "--never", "__stack_chk_fail", "--out", tmp]), \
                 contextlib.redirect_stdout(out):
                paths.main()
            self.assertIn("CertifiedGuarded", out.getvalue())
            self.assertIn(f"{SLOT:#x}", out.getvalue())
            # paths on plain names shifted.HOW, not CertifiedGuarded
            out = io.StringIO()
            with mock.patch.object(sys, "argv", ["x", "--elf", str(elf), "--function", "plain", "--out", tmp]), \
                 contextlib.redirect_stdout(out):
                paths.main()
            self.assertIn(shifted.HOW, out.getvalue())
            self.assertNotIn("CertifiedGuarded", out.getvalue())

    def test_a_version_that_does_not_open_the_claim(self):
        words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        with tempfile.TemporaryDirectory() as tmp, mock.patch.object(check, "claims_open", return_value=set()), mock.patch.object(check, "run") as run:
            elf = Path(tmp) / "g.elf"
            elf.write_bytes(guarded_program([("f", TEXT, words, 0x12, 1)]))
            for more in (["--never", "__stack_chk_fail"], []):
                with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", tmp, "--lean", "lean", *more]), self.assertRaises(SystemExit) as stop:
                    check.main()
                if more:
                    self.assertEqual(str(stop.exception), "ERROR: --never is not supported yet for a file that is loaded at any address: this check does not support that claim yet")
            run.assert_not_called()

    def test_check_passes_guard_slot_and_prints_qarma3_when_signs(self):
        words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        data = guarded_program([("f", TEXT, words, 0x12, 1)])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elf = root / "g.elf"
            elf.write_bytes(data)
            folder = root / "OpenDoor"
            (folder / "f").mkdir(parents=True)
            (folder / "f.lean").write_text(listing.describe(elf, "f")[1], encoding="utf-8")
            for part in check.PARTS:
                (folder / "f" / f"{part}.lean").write_text(f"-- {part}\n", encoding="utf-8")

            def run_check(signs):
                answer = {
                    "guard": {"signs": signs},
                    "claim": check.CLAIMS + "Memory.CertifiedGuarded",
                    "statement": "S", "example": "E", "definitions": [],
                    "axioms": ["propext"], "replayed": 1, "shown_by": "certified",
                }
                def fake(command, _folder, file, *more):
                    if "--deps-json" in more:
                        return 0, json.dumps({"imports": [{"result": {"imports": []}, "errors": []}]})
                    if file == check.JUDGE:
                        return 0, json.dumps(answer)
                    return 0, ""
                out = io.StringIO()
                with mock.patch.object(check, "run", side_effect=fake) as mrun, \
                     mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f", "--dir", tmp,
                                                     "--never", "__stack_chk_fail", "--lean", "lean"]), \
                     contextlib.redirect_stdout(out):
                    code = check.main()
                return code, out.getvalue(), mrun.call_args.args

            code, said, args = run_check(False)
            self.assertEqual(code, 0)
            self.assertIn(f"guard:{SLOT}", args)
            self.assertIn("anywhere", args)
            self.assertIn("STACK GUARD.", said)
            self.assertNotIn("QARMA3", said)
            self.assertNotIn("Example.can_hold shows", said)

            code_s, said_s, _ = run_check(True)
            self.assertEqual(code_s, 0)
            self.assertIn("STACK GUARD.", said_s)
            self.assertIn("signs its return address", said_s)
            self.assertIn("QARMA3", said_s)


    def test_check_other_symbol_with_never_reports_symbol_not_unused_never(self):
        """A wrong relocation symbol at the slot must report the symbol mismatch, not '--never ...: no call of it'."""
        words = (*load_slot(SLOT, 3, 1, 1, TEXT), 0xB4000040, RET, test_shifted.bl(TEXT + 16, STUB))
        data = guarded_program(
            [("f", TEXT, words, 0x12, 1)],
            relocations=[(SLOT, GLOB_DAT, 3, 0)],   # sym 3 = other_sym, not __stack_chk_guard
        )
        with tempfile.TemporaryDirectory() as tmp:
            elf = Path(tmp) / "other.elf"
            elf.write_bytes(data)
            with mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", "f",
                                                 "--dir", tmp, "--never", "__stack_chk_fail", "--lean", "lean"]):
                with self.assertRaises(SystemExit) as cm:
                    check.main()
        msg = str(cm.exception)
        self.assertIn("other_sym", msg)
        self.assertIn("__stack_chk_guard", msg)
        self.assertNotIn("no call of it", msg)

    def test_check_guarded_callee_arguments_and_output(self):
        """check.py passes guard-reads/callee-reaches, lists all guarders, and names callee __stack_chk_fail calls."""
        inner_at = TEXT
        inner_words = (*load_slot(SLOT, 3, 1, 1, inner_at), 0xB4000040, RET, test_shifted.bl(inner_at + 16, STUB))
        outer_at = TEXT + 0x40
        outer_words = (*load_slot(SLOT, 3, 1, 1, outer_at), test_shifted.bl(outer_at + 8, inner_at),
                       0xB4000040, RET, test_shifted.bl(outer_at + 20, STUB))
        plain_at = TEXT + 0x80
        plain_words = (test_shifted.bl(plain_at, inner_at), RET)
        data = guarded_program([
            ("inner", inner_at, inner_words, 0x12, 1),
            ("outer", outer_at, outer_words, 0x12, 1),
            ("outer_plain", plain_at, plain_words, 0x12, 1),
        ])
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            elf = root / "pair.elf"
            elf.write_bytes(data)
            folder = root / "OpenDoor"
            for fn in ("inner", "outer", "outer_plain"):
                (folder / fn).mkdir(parents=True)
                (folder / f"{fn}.lean").write_text(listing.describe(elf, fn)[1], encoding="utf-8")
                for part in check.PARTS:
                    (folder / fn / f"{part}.lean").write_text(f"-- {part}\n", encoding="utf-8")

            def run_for(fn):
                answer = {
                    "guard": {"signs": False},
                    "claim": check.CLAIMS + "Memory.CertifiedGuarded",
                    "statement": "S", "example": "E", "definitions": [],
                    "callees": [{"theorem": "OpenDoor.inner.result", "claim": check.CLAIMS + "Memory.CertifiedGuarded",
                                 "signs": False, "statement": "SC", "shown_by": "certified", "left_out": []}],
                    "axioms": ["propext"], "replayed": 1, "shown_by": "certified",
                }
                def fake(command, _folder, file, *more):
                    if "--deps-json" in more:
                        return 0, json.dumps({"imports": [{"result": {"imports": []}, "errors": []}]})
                    if file == check.JUDGE:
                        return 0, json.dumps(answer)
                    return 0, ""
                out = io.StringIO()
                with mock.patch.object(check, "run", side_effect=fake) as mrun, \
                     mock.patch.object(sys, "argv", ["check", "--elf", str(elf), "--function", fn, "--callee", "inner",
                                                     "--dir", tmp, "--never", "__stack_chk_fail", "--lean", "lean"]), \
                     contextlib.redirect_stdout(out):
                    code = check.main()
                return code, out.getvalue(), mrun.call_args.args

            code1, said1, args1 = run_for("outer")
            self.assertEqual(code1, 0)
            self.assertIn(f"guard:{SLOT}", args1)
            self.assertIn("guard-reads:outer,inner", args1)
            self.assertIn("callee-reaches:inner:", args1)
            self.assertIn("STACK GUARD. outer and inner read the stack guard.", said1)
            self.assertIn("The function calls __stack_chk_fail at instruction 5. Its code was not compared.", said1)
            self.assertIn("The callee inner calls __stack_chk_fail at instruction 4. Its code was not compared.", said1)
            self.assertIn(f"The code of inner takes addresses in the program file (instruction 0). No data bytes were compared. Of the place at {SLOT:#x}", said1)

            code2, said2, args2 = run_for("outer_plain")
            self.assertEqual(code2, 0)
            self.assertIn(f"guard:{SLOT}", args2)
            self.assertIn("guard-reads:inner", args2)
            self.assertIn("callee-reaches:inner:", args2)
            self.assertIn("STACK GUARD. inner reads the stack guard.", said2)
            self.assertIn("The callee inner calls __stack_chk_fail at instruction 4. Its code was not compared.", said2)
            self.assertNotIn("The function calls __stack_chk_fail", said2)

    def test_never_is_not_dropped_when_the_listing_fails(self):
        """If the calls can't be read, no call is known to be left out. With --never this ends the run, with the reason that the listing gives."""
        with tempfile.TemporaryDirectory() as folder, mock.patch.object(paths.listing, "describe", side_effect=ValueError("the reason")):
            moved, fixed = Path(folder, "moved"), Path(folder, "fixed")
            moved.write_bytes(guarded_program())
            fixed.write_bytes(guarded_program().replace(struct.pack("<HH", 3, 183), struct.pack("<HH", 2, 183), 1))
            self.assertEqual(paths.reached(moved, "f", []), ([], {}, {}))
            with self.assertRaises(SystemExit) as stop:
                paths.reached(moved, "f", [], [stack_guard.FAIL])
            self.assertEqual(str(stop.exception), "ERROR: f: the reason")
            # A program with fixed addresses: as before there was a guard, with and without --never.
            self.assertFalse(shifted.movable(fixed.read_bytes()))
            self.assertEqual(paths.reached(fixed, "f", []), ([], {}, {}))
            with self.assertRaisesRegex(SystemExit, f"--never {stack_guard.FAIL}: no call of it in f"):
                paths.reached(fixed, "f", [], [stack_guard.FAIL])

    def test_the_slot_is_looked_for_once(self):
        """Also when the answer is that there is none, or a refusal."""
        for relocations, want in ((((SLOT, GLOB_DAT, 1, 0),), SLOT), ((), None), (((SLOT, GLOB_DAT, 1, 8),), "addend")):
            file = shifted.File(guarded_program(relocations=relocations))
            with mock.patch.object(stack_guard, "_slot", wraps=stack_guard._slot) as search:
                for _ in range(3):
                    if want == "addend":
                        with self.assertRaisesRegex(ValueError, want):
                            stack_guard.slot(file)
                    else:
                        self.assertEqual(stack_guard.slot(file), want)
            self.assertEqual(search.call_count, 1)

    def test_conditions_of_this_claim_are_explained(self):
        """`allowed` gets the argument registers here, not the state. Both kinds of limit are printed, and what `x 1` means."""
        found = {"allowed": "x 1 < 5#64", "inputs": "[⟨0, 0, 32, r⟩]"}
        said = check.leave_out_lines(found, True)
        for part in ("does not meet all of these conditions", "  x 1 < 5#64\n", "limits for bits of the argument registers: [⟨0, 0, 32, r⟩]",
                     "If its name is x, `x 0` is the number in x0 when the function is called"):
            self.assertIn(part, said)
        self.assertNotIn("If its name is x", check.leave_out_lines(found))
        self.assertNotIn("If its name is x", check.leave_out_lines({"inputs": "[I]"}, True))
        self.assertEqual(check.leave_out_lines({}, True), "")

    def test_what_each_function_reaches(self):
        edges = {"f": ["g", "h"], "g": ["k"], "h": ["k"], "k": []}
        code = {n: (TEXT, (ADD, RET)) for n in ("f", "h", "g", "k")}
        fixed = guarded_program().replace(struct.pack("<HH", 3, 183), struct.pack("<HH", 2, 183), 1)
        for data in (guarded_program(), fixed):
            self.assertEqual(check.guards(data, edges, code), (None, [], {"k": [], "g": ["k"], "h": ["k"], "f": ["k", "g", "h"]}))
        code["g"] = TEXT, (*load_slot(SLOT, 3, 1, 1, TEXT), RET)
        self.assertEqual(check.guards(guarded_program(), edges, code)[:2], (SLOT, ["g"]))

    def test_wrong_statements_for_the_trials(self):
        """tricks_guard.py changes one thing in each statement."""
        text = "def Certificate_ : Prop := CertifiedGuarded false slot [] code (fun base => [OpenDoor.g.code base]) [] []\n  (fun _ _ _ => True) 80 v\n\n"
        form = tricks_guard.FORM.search(text)
        cases = tricks_guard.tricks(form[1], form[2], form[3], ["OpenDoor.g.code base"], form[5])
        right = cases.pop("the right statement with a hole in its proof")[0]
        self.assertEqual("def Certificate_ : Prop := " + right + "\n\n", text)
        self.assertEqual(len({s for s, _ in cases.values()} - {right}), len(cases))
        self.assertEqual(len(cases), 11)

    def test_copy_relocation_in_a_file_without_symbols(self):
        file = mock.Mock(tags={}, relocations=[(SLOT, stack_guard.COPY, 1, 0)])
        with self.assertRaisesRegex(ValueError, "no table of symbols"):
            stack_guard._overlapping_relocs(file, SLOT, 8)

    def test_judge_matches_certified_guarded_and_check_args(self):
        """judge.lean parses the guard flags check.py sends and matches CertifiedGuarded's leading parameters."""
        judge_text = (check.ROOT / "tools/open_door/judge.lean").read_text(encoding="utf-8")
        for token in ('"guard:"', '"guard-reads:"', '"callee-reaches:"', "guardedShape",
                      "#[`signs, `slot, `data, `f, `reaches]"):
            self.assertIn(token, judge_text)
        claim_text = (check.ROOT / "CertiFFI/Card/Entry/CallSafety/GuardedAnywhere.lean").read_text(encoding="utf-8")
        self.assertIn(
            "structure CertifiedGuarded (signs : Bool) (slot : Nat) (data : List Constant) "
            "(f : BitVec 64 → Claim.Code) (reaches : BitVec 64 → List Claim.Code)",
            claim_text,
        )

if __name__ == "__main__":
    unittest.main()
