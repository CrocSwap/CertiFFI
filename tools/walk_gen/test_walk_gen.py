#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Unit tests for generic tools/walk_gen/ (D2907 Stages A & B)."""

import sys
import unittest
from pathlib import Path

_TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from walk_gen.encodings import ENCODINGS, RULES, decode, opcode_mask
from walk_gen.kernel_encodings import ALL_ENCODINGS, ALL_RULES


class WalkGenEncodingTests(unittest.TestCase):
    def test_all_encodings_disjoint_and_exact(self):
        tags = set()
        for tag, value, mask, layout in ALL_ENCODINGS:
            self.assertNotIn(tag, tags, f"duplicate tag {tag}")
            tags.add(tag)
            self.assertEqual(value & mask, value, f"value outside mask for {tag}")
            for other, rhs, fixed, _ in ALL_ENCODINGS:
                if other != tag:
                    self.assertNotEqual(
                        (value ^ rhs) & mask & fixed, 0,
                        f"overlapping encodings: {tag} vs {other}",
                    )
            if layout:
                with self.assertRaises(ValueError):
                    opcode_mask(layout + layout)
        self.assertEqual(len(ENCODINGS), len(RULES))
        self.assertEqual(len(ALL_ENCODINGS), len(ALL_RULES))

    def test_indexed_byte_decode_and_proof_scope(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span, operand

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        span = Span("Indexed", "indexed", 2, 2, "T", "t", "")
        ret = decode("indexed", 1, 0xD65F03C0)
        for tag, base in (("ldrbReg", 0x38600800), ("strbReg", 0x38200800)):
            for rm, rn, rt in ((0, 30, 1), (7, 7, 7), (31, 2, 3), (2, 31, 3), (2, 3, 31)):
                for opt in range(8):
                    for scale in range(2):
                        word = base | rm << 16 | opt << 13 | scale << 12 | rn << 5 | rt
                        if opt not in (2, 3, 6, 7):
                            with self.assertRaisesRegex(ValueError, "reserved register offset"):
                                decode("indexed", 0, word, ALL_ENCODINGS)
                            continue
                        row = decode("indexed", 0, word, ALL_ENCODINGS)
                        self.assertEqual(row.fields, (rm, opt, scale, rn, rt))
                        self.assertEqual(operand(row), f".{tag} ⟨{rm}, {opt}, {scale}, {rn}, {rt}⟩")
                        rows = (row, ret)
                        self.assertTrue(can_emit_blocks(rows))
                        lean = render_blocks(cfg, span, 0, rows)
                        self.assertIn("public import CertiFFI.Card.Walk.OpStepIndexed", lean)
                        if tag == "ldrbReg":
                            self.assertIn("stepIndexedLoadTimed good det (IndexedRead.ldrbReg ", lean)
                            self.assertIn("hRead_0", lean)
                            self.assertIn("(IsaWitness.Release.Export.Walk.Table.alignedByte _)", lean)
                        else:
                            self.assertIn("stepStrbRegExtTimed ", lean)
                        self.assertEqual("hSp_0" in lean, rn == 31)
                        self.assertNotIn("hAl_0", lean)

    def test_indexed_widths_and_signed_results(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        cases = [
            (0x387FFBFF, "ldrbReg", (31, 7, 1, 31, 31)),
            (0x78625821, "ldrhReg", (2, 2, 1, 1, 1)),
            (0x783FFBFF, "strhReg", (31, 7, 1, 31, 31)),
            (0xB8604800, "ldrReg", (0, 0, 2, 0, 0, 0)),
            (0xF87FDBFF, "ldrReg", (1, 31, 6, 1, 31, 31)),
            (0x38A26821, "ldrsbReg", (0, 2, 3, 0, 1, 1)),
            (0x38FFFBFF, "ldrsbReg", (1, 31, 7, 1, 31, 31)),
            (0x78A24821, "ldrshReg", (0, 2, 2, 0, 1, 1)),
            (0x78FFFBFF, "ldrshReg", (1, 31, 7, 1, 31, 31)),
            (0xB8BFFBFF, "ldrswReg", (31, 7, 1, 31, 31)),
        ]
        rows = [decode("loads", i, w, ALL_ENCODINGS) for i, (w, _, _) in enumerate(cases)]
        rows.append(decode("loads", len(rows), 0xD65F03C0))
        span = Span("Loads", "loads", len(rows), len(rows), "T", "t", "")
        self.assertTrue(can_emit_blocks(rows))
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("Timed 10 E", lean)
        for i, (word, tag, fields) in enumerate(cases):
            self.assertEqual((rows[i].tag, rows[i].fields), (tag, fields))
            with self.assertRaisesRegex(ValueError, "reserved register offset"):
                decode("reserved", i, word & ~(1 << 14), ALL_ENCODINGS)
            self.assertEqual(f"hSp_{i}" in lean, fields[-2] == 31)
            self.assertEqual(f"hAl_{i}" in lean, tag not in ("ldrbReg", "ldrsbReg"))
            if tag == "strhReg":
                self.assertIn("stepStrhRegTimed ", lean)
                self.assertIn(f"hWr_{i}", lean)
            else:
                self.assertIn(f"stepIndexedLoadTimed good det (IndexedRead.{tag} ", lean)
                self.assertIn(f"hRead_{i}", lean)
                signed = "true" if tag.startswith("ldrs") else "false"
                self.assertIn(f"{signed} (Sail.BitVec.castWidth d_{i})", lean)

    def test_scalar_operand_boundaries(self):
        # Assembled independently, including aliases, SP/ZR and signed extrema.
        cases = [
            (0xB821DBE0, "strReg", (0, 1, 6, 1, 31, 0)),
            (0xF83FFBFF, "strReg", (1, 31, 7, 1, 31, 31)),
            (0x381003FF, "sturb", (256, 31, 31)),
            (0x380FF021, "sturb", (255, 1, 1)),
            (0x781003FF, "sturh", (256, 31, 31)),
            (0x780FF021, "sturh", (255, 1, 1)),
            (0x385003FF, "ldurb", (256, 31, 31)),
            (0x385F8061, "ldurb", (504, 3, 1)),
            (0x785003FF, "ldurh", (256, 31, 31)),
            (0x78407008, "ldurh", (7, 0, 8)),
            (0xCB20C129, "subExtend", (1, 0, 6, 0, 9, 9)),
            (0x4B2113E0, "subExtend", (0, 1, 0, 4, 31, 0)),
            (0xCB3FF01F, "subExtend", (1, 31, 7, 4, 0, 31)),
            (0x0B2113E0, "addExtend", (0, 1, 0, 4, 31, 0)),
            (0x8B3FF01F, "addExtend", (1, 31, 7, 4, 0, 31)),
            (0x9BA20C20, "umaddl", (2, 3, 1, 0)),
            (0x9BBF7FFF, "umaddl", (31, 31, 31, 31)),
            (0x1B039041, "msub", (0, 3, 4, 2, 1)),
            (0x9B1FFFFF, "msub", (1, 31, 31, 31, 31)),
            (0x7A5F100F, "ccmpReg", (0, 31, 1, 0, 15)),
            (0xFA40D3E0, "ccmpReg", (1, 0, 13, 31, 0)),
            (0x1080001F, "adr", (0, 262144, 31)),
            (0x707FFFE1, "adr", (3, 262143, 1)),
            (0xD503201F, "nop", ()),
        ]
        for word, tag, fields in cases:
            row = decode("scalar", 3, word, ALL_ENCODINGS)
            self.assertEqual((row.tag, row.fields, row.flow, row.targets), (tag, fields, "next", (4,)))
            with self.assertRaises(ValueError):
                decode("base", 3, word)

    def test_register_branch_successors(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks, split_basic_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0xB5000040, 0xB6F8003E, 0xB7FFFFC1, 0xD65F03C0]
        rows = [decode("branch", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        span = Span("Branch", "branch", len(rows), len(rows), "T", "t", "")
        self.assertEqual([r.targets for r in rows], [(2, 1), (2, 2), (0, 3), ()])
        self.assertEqual(rows[1].fields, (1, 31, 1, 30))
        self.assertEqual(rows[2].fields, (1, 31, 16382, 1))
        self.assertEqual([b.kind for b in split_basic_blocks(rows)], ["cbnz", "tbz", "tbnz"])
        self.assertTrue(can_emit_blocks(rows))
        lean = render_blocks(cfg, span, 0, rows)
        for i, step in enumerate(("Cbnz", "Tbz", "Tbnz")):
            self.assertEqual(lean.count(f"step{step} good"), 2)
            for arm in ("taken", "fall"):
                self.assertIn(f"theorem block{i}_{arm} ", lean)
        self.assertIn("(!cbzIsZero ", lean)
        self.assertIn("(!tbzIsZero ", lean)

        for base, width in ((0x35000000, 19), (0x36000000, 14), (0x37000000, 14)):
            for delta in (-(1 << (width - 1)), (1 << (width - 1)) - 1):
                w = base | ((delta % (1 << width)) << 5) | 31
                r = decode("edge", 0, w, ALL_ENCODINGS)
                self.assertEqual(r.targets, (delta, 1))
                self.assertEqual((r.fields[0], r.fields[-1]), (0, 31))
                self.assertFalse(can_emit_blocks([r, rows[-1]]))
                with self.assertRaisesRegex(ValueError, "both successors"):
                    render_blocks(cfg, span, 0, [r, rows[-1]])
            self.assertFalse(can_emit_blocks([decode("edge", 0, base, ALL_ENCODINGS)]))

    def test_scalar_timed_block(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0x38624822, 0x383FFBFF, 0x381003FF, 0xB821DBE0, 0xF83FFBFF,
                 0x0B211020, 0x8B3FF002, 0x9BA20C20, 0x9BBF7FFF, 0x1B039041,
                 0x9B1FFFFF, 0x1080001F, 0x707FFFE1, 0xD65F03C0]
        rows = [decode("scalar", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        span = Span("Scalar", "scalar", len(rows), len(rows), "T", "t", "")
        self.assertTrue(can_emit_blocks(rows))
        lean = render_blocks(cfg, span, 0, rows)
        for step in ("IndexedLoad", "StrbRegExt", "Sturb", "StrReg", "AddExtendGpr",
                     "Umaddl", "Msub", "Adr"):
            self.assertIn(f"step{step}Timed ", lean)
        self.assertIn("Timed 13 E", lean)
        for i in (1, 2, 3, 4):
            self.assertIn(f"hSp_{i}", lean)
            self.assertIn(f"hWr_{i}", lean)
        for i in (3, 4):
            self.assertIn(f"hAl_{i}", lean)

    def test_signed_immediate_and_unscaled(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0x39BFFFFF, 0x39C00021, 0x79BFFFE0, 0x79C0001F, 0xB9BFFFFF,
                 0x389003FF, 0x38CFF021, 0x789003E0, 0x78CFF01F, 0xB89003FF, 0xD65F03C0]
        rows = [decode("offset", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        tags = ["ldrsbU", "ldrsbU", "ldrshU", "ldrshU", "ldrswU",
                "ldursb", "ldursb", "ldursh", "ldursh", "ldursw"]
        self.assertEqual([r.tag for r in rows[:-1]], tags)
        self.assertEqual(rows[0].fields, (0, 4095, 31, 31))
        self.assertEqual(rows[5].fields, (0, 256, 31, 31))
        self.assertEqual(rows[6].fields, (1, 255, 1, 1))
        self.assertEqual(rows[9].fields, (256, 31, 31))
        self.assertTrue(can_emit_blocks(rows))
        span = Span("Offsets", "offset", len(rows), len(rows), "T", "t", "")
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("Timed 10 E", lean)
        self.assertIn("(IsaWitness.Release.Export.Walk.Table.alignedByte _)", lean)
        self.assertNotIn("simp [Mem.Store.isAligned", lean)
        for i, tag in enumerate(tags):
            self.assertIn(f"stepOffsetLoadTimed good det (OffsetRead.{tag} ", lean)
            self.assertIn(f"true (Sail.BitVec.castWidth d_{i})", lean)
            self.assertIn(f"hRead_{i}", lean)
            self.assertEqual(f"hAl_{i}" in lean, tag not in ("ldrsbU", "ldursb"))
            self.assertEqual(f"hSp_{i}" in lean, rows[i].fields[-2] == 31)

    def test_unsigned_unscaled(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        # Loads and stores of a byte or halfword at a signed offset, then SUB with an extended register.
        words = [0x385003FF, 0x385F8061, 0x785003FF, 0x78407008, 0x781003FF, 0x78001008,
                 0xCB20C129, 0xCB2263FF, 0xD65F03C0]
        rows = [decode("offset", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        self.assertTrue(can_emit_blocks(rows))
        lean = render_blocks(cfg, Span("Offsets", "offset", len(rows), len(rows), "T", "t", ""), 0, rows)
        self.assertIn("Timed 8 E", lean)
        for i, tag in enumerate(("ldurb", "ldurb", "ldurh", "ldurh")):
            self.assertIn(f"stepOffsetLoadTimed good det (OffsetRead.{tag} ", lean)
            self.assertIn(f"false (Sail.BitVec.castWidth d_{i})", lean)
            self.assertIn(f"hRead_{i}", lean)
        for i in (4, 5):
            self.assertIn(f"hWr_{i}", lean)
        self.assertEqual(lean.count("stepSturhTimed good det "), 2)
        for i in range(6):
            self.assertEqual(f"hAl_{i}" in lean, i >= 2)
            self.assertEqual(f"hSp_{i}" in lean, i in (0, 2, 4))
        for step in ("SubExtendGpr", "SubExtendSp"):
            self.assertIn(f"step{step}Timed ", lean)
        self.assertIn("extendedValue true (AddSubExtend.Sub.operands ", lean)
        for module in ("OpStepSigned", "OpStepIndexed", "OpStepScalar"):
            self.assertIn("CertiFFI.Card.Walk." + module, lean)

    def test_extended_add_and_cmp(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0x0B2113E0, 0x8B3FF01F, 0x8B3F73FF, 0x6B2113FF, 0xEB3FF3E0,
                 0xEB3F73FF, 0x9A810002, 0xD65F03C0]
        rows = [decode("extended", i, word, ALL_ENCODINGS) for i, word in enumerate(words)]
        self.assertEqual(rows[3].fields, (0, 1, 0, 4, 31, 31))
        self.assertEqual(rows[4].fields, (1, 31, 7, 4, 31, 0))
        self.assertEqual(rows[5].tag, "subsExtend")
        self.assertTrue(can_emit_blocks(rows))
        span = Span("Extend", "extended", len(rows), len(rows), "T", "t", "")
        lean = render_blocks(cfg, span, 0, rows)
        for step in ("AddExtendGpr", "AddExtendSp", "SubsExtend", "Csel"):
            self.assertIn(f"step{step}Timed ", lean)
        self.assertIn("Timed 7 E", lean)
        self.assertIn("b0_sp_3", lean)
        self.assertIn("b0_fl_6", lean)
        for sf in range(2):
            for base in (0x0B200000, 0x4B200000, 0x6B200000):
                for opt in range(8):
                    for shift in range(8):
                        word = sf << 31 | base | 31 << 16 | opt << 13 | shift << 10 | 0x3FF
                        if shift > 4:
                            with self.assertRaisesRegex(ValueError, "reserved extended shift"):
                                decode("reserved", 0, word, ALL_ENCODINGS)
                        else:
                            row = decode("valid", 0, word, ALL_ENCODINGS)
                            self.assertEqual(row.fields, (sf, 31, opt, shift, 31, 31))
                            self.assertTrue(can_emit_blocks((row, rows[-1])))

    def test_signed_multiply_long_and_alias(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0x9B220C20, 0x9B227C20, 0x9B3F7FFF, 0xD65F03C0]
        rows = [decode("signed", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        self.assertEqual([r.tag for r in rows[:-1]], ["smaddl"] * 3)
        self.assertEqual([r.fields for r in rows[:-1]],
                         [(2, 3, 1, 0), (2, 31, 1, 0), (31, 31, 31, 31)])
        span = Span("Signed", "signed", len(rows), len(rows), "T", "t", "")
        self.assertTrue(can_emit_blocks(rows))
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("Timed 3 E", lean)
        self.assertIn("stepSmaddlTimed ", lean)
        self.assertIn("Multiply.Smaddl.op ", lean)
        with self.assertRaises(ValueError):
            decode("smsubl", 0, words[0] | 0x8000, ALL_ENCODINGS)

    def test_nop_checks_the_hint_case_directly(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0xD503201F, 0x9BA20C20, 0xD503201F, 0xD65F03C0]
        rows = [decode("nop", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        span = Span("Hint", "hint", len(rows), len(rows), "T", "t", "")
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("nonSysIndices : List Nat := [1]", lean)
        self.assertIn("stepNopTimed ", lean)
        self.assertIn("stepUmaddlTimed ", lean)
        self.assertIn("Timed 3 E", lean)
        with self.assertRaises(ValueError):
            decode("yield", 0, 0xD503203F, ALL_ENCODINGS)

    def test_conditional_compare_flags(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        words = [0xFA483002, 0x7A5FFBEF, 0xBA400800, 0x9A8E33EE, 0xD65F03C0]
        rows = [decode("compare", i, w, ALL_ENCODINGS) for i, w in enumerate(words)]
        self.assertEqual(rows[1].fields, (0, 31, 15, 31, 15))
        self.assertEqual(rows[2].fields, (1, 0, 0, 0, 0))
        span = Span("Compare", "compare", len(rows), len(rows), "T", "t", "")
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("atState s₀ g sp (some fl) V", lean)
        self.assertNotIn("atState s₀ g sp some fl V", lean)
        for name in ("CcmpReg", "CcmpImm", "CcmnImm", "Csel"):
            self.assertIn(f"step{name}Timed ", lean)
        for flags in ("false true", "true true", "true false"):
            self.assertIn(f"compareU {flags} ", lean)
        self.assertIn("Timed 4 E", lean)

    def test_scalar_reserved_fields(self):
        for wide in range(2):
            for opt in range(8):
                for shift in range(8):
                    word = 0x0B200000 | wide << 31 | opt << 13 | shift << 10
                    if shift > 4:
                        with self.assertRaisesRegex(ValueError, "reserved extended shift"):
                            decode("ext", 0, word, ALL_ENCODINGS)
                    else:
                        row = decode("ext", 0, word, ALL_ENCODINGS)
                        self.assertEqual(row.fields, (wide, 0, opt, shift, 0, 0))
                for scale in range(2):
                    word = 0xB8200800 | wide << 30 | opt << 13 | scale << 12
                    if opt not in (2, 3, 6, 7):
                        with self.assertRaisesRegex(ValueError, "reserved register offset"):
                            decode("str", 0, word, ALL_ENCODINGS)
                    else:
                        row = decode("str", 0, word, ALL_ENCODINGS)
                        self.assertEqual(row.fields, (wide, 0, opt, scale, 0, 0))

    def test_decode_kernel_sample_words(self):
        samples = [
            (0xAB080128, "addsShift"),   # adds x8, x9, x8
            (0xB100093F, "addsImm"),     # cmn x9, #0x2
            (0x9A0C0108, "adc"),         # adc x8, x8, x12
            (0xBA1F014D, "adcs"),        # adcs x13, x10, xzr
            (0xDA1F03E9, "sbc"),         # ngc x9, xzr
            (0xFA1F01BF, "sbcs"),        # sbcs xzr, x13, xzr
            (0x9B0E7D46, "madd"),        # mul x6, x10, x14
            (0x9BCE7D6D, "umulh"),       # umulh x13, x11, x14
            (0x937FFD29, "sbfm"),        # asr x9, x9, #63
            (0x331F7A8B, "bfm"),         # bfi w11, w20, #1, #31
            ((0x1388 << 16) | 0x1D0E, "extr"),  # ror w14, w8, #7
            (0x9A8E33EE, "csel"),        # csel x14, xzr, x14, cc
            (0xDA9F93E8, "csinv"),       # csetm x8, hi
            (0xCA1402C8, "eorShift"),    # eor x8, x22, x20
            (0xD24002D8, "eorImm"),      # eor x24, x22, #0x1
            (0xB207C7E8, "orrImm"),      # mov x8, #0x606060606060606
            (0xEA19011F, "andsShift"),   # tst x8, x25
            (0x5AC0094A, "rev"),         # rev w10, w10
            (0xDAC00D08, "rev"),         # rev x8, x8
            (0x5AC00400, "rev16"),       # rev16 w0, w0
            (0x9AC20820, "udiv"),        # udiv x0, x1, x2
            (0x1AC20820, "udiv"),        # udiv w0, w1, w2
            (0x9AC20C20, "sdiv"),        # sdiv x0, x1, x2
            (0x1ADF0C20, "sdiv"),        # sdiv w0, w1, wzr
            (0xDAC01020, "clz"),         # clz x0, x1
            (0x5AC01020, "clz"),         # clz w0, w1
            (0x9B427C20, "smulh"),       # smulh x0, x1, x2
            (0xCA220020, "eonShift"),    # eon x0, x1, x2
            (0x4AA21C20, "eonShift"),    # eon w0, w1, w2, asr #7
            (0xF8408E68, "ldrPre"),      # ldr x8, [x19, #8]!
            (0xB85FCC20, "ldrPre"),      # ldr w0, [x1, #-4]!
            (0x38401C20, "ldrbPre"),     # ldrb w0, [x1, #1]!
            (0x78402C20, "ldrhPre"),     # ldrh w0, [x1, #2]!
            (0x381FFC20, "strbPre"),     # strb w0, [x1, #-1]!
            (0x78002C3F, "strhPre"),     # strh wzr, [x1, #2]!
            (0x7800443F, "strhPost"),    # strh wzr, [x1], #4
            (0xDAC00508, "rev16"),       # rev16 x8, x8
            (0x9AD626A8, "lsrv"),        # lsr x8, x21, x22
            (0xF2C00028, "movk"),        # movk x8, #0x1, lsl #32
            (0x9280000F, "movn"),        # mov x15, #-1
            (0xB840442A, "ldrPost"),     # ldr w10, [x1], #4
            (0xB800450A, "strPost"),     # str w10, [x8], #4
            (0xB85C4168, "ldur"),        # ldur w8, [x11, #-60]
            (0xA8817C3F, "stpPost"),     # stp xzr, xzr, [x1], #16
            (0xD50330FF, "sb"),          # sb
            (0xD503415F, "msrImm"),      # msr dit, #1
            (0xD51B42B0, "msr"),         # msr dit, x16
            (0xD53B42B0, "mrs"),         # mrs x16, dit
        ]
        for word, expected_tag in samples:
            row = decode("sample", 0, word, encodings=ALL_ENCODINGS, allow_dit_sys=True)
            self.assertEqual(row.tag, expected_tag, f"word {word:#010x}")

    def test_every_word_of_the_reversals(self):
        """All 8192 words: both widths, both bits of the operation, all registers. Arm's manual, REV, REV16, REV32 and RBIT."""
        meaning = {(0, 0b00): "rbit", (1, 0b00): "rbit", (0, 0b01): "rev16", (1, 0b01): "rev16", (0, 0b10): "rev", (1, 0b11): "rev",
                   (1, 0b10): None,  # REV32 of an X register. The tool does not support it.
                   (0, 0b11): None}  # Undefined.
        count = 0
        for (sf, opc), tag in meaning.items():
            for rn in range(32):
                for rd in range(32):
                    word = sf << 31 | 0x5AC00000 | opc << 10 | rn << 5 | rd
                    self.assertEqual(word & 0x7FFFF000, 0x5AC00000)
                    count += 1
                    if tag is None:
                        with self.assertRaises(ValueError):
                            decode("group", 0, word, encodings=ALL_ENCODINGS, allow_dit_sys=True)
                        continue
                    row = decode("group", 0, word, encodings=ALL_ENCODINGS, allow_dit_sys=True)
                    self.assertEqual((row.tag, row.fields), (tag, (sf, sf, rn, rd) if tag == "rev" else (sf, rn, rd)))
        self.assertEqual(count, 1 << 13)

    def test_decode_rejects_bad_rev_and_disallowed_sys(self):
        # REV with sf != opcLow (0xDAC00800 is Rev32, 0x5AC00C00 is UNALLOCATED)
        with self.assertRaises(ValueError):
            decode("bad_rev", 0, 0xDAC00800, encodings=ALL_ENCODINGS, allow_dit_sys=True)
        with self.assertRaises(ValueError):
            decode("bad_rev", 0, 0x5AC00C00, encodings=ALL_ENCODINGS, allow_dit_sys=True)
        # msr/msrImm/sb rejected when allow_dit_sys=False
        for w in (0xD50330FF, 0xD503415F, 0xD51B42B0):
            with self.assertRaises(ValueError):
                decode("bad_sys", 0, w, encodings=ALL_ENCODINGS, allow_dit_sys=False)

    def test_non_sese_early_exit_and_bypass_fallback(self):
        from walk_gen.emit_walk import render_region_skeleton
        from walk_gen.encodings import Row
        from walk_gen.encodings import Row
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="TestNS", import_prefix="TestNS")
        span = Span("EarlyExit", "early_exit", 6, 6, "T", "t", "")
        # Loop [1, 3] with early exit at idx 2 jumping to 5 (outside [1, 4])
        rows = (
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (1,)),
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (2,)),
            Row(0xB4000060, "cbz", (1, 3, 0), "branch", (5, 3)),
            Row((0x54 << 24) | (0xFF << 16) | 0xFFC1, "condBranch", (-2, 1), "branch", (1, 4)),
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (5,)),
            Row((0xD65F << 16) | 0x03C0, "ret", (30,), "indirect", ()),
        )
        out = render_region_skeleton(cfg, span, 0, rows)
        self.assertIn("theorem loop0_dowhile", out)
        self.assertNotIn("hGap0_1", out)

        # Guarded loop [2, 3] with guard 1->5 and bypass jump at 4->6 skipping merge 5
        span2 = Span("BypassJump", "bypass_jump", 7, 7, "T", "t", "")
        rows2 = (
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (1,)),
            Row(0xB4000080, "cbz", (1, 4, 0), "branch", (5, 2)),
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (3,)),
            Row(0x54FFFFE1, "condBranch", (-1, 1), "branch", (2, 4)),
            Row((0x14 << 24) | 2, "jump", (2,), "jump", (6,)),
            Row(0x8B010000, "addShift", (1, 0, 1, 0, 0, 0), "next", (6,)),
            Row((0xD65F << 16) | 0x03C0, "ret", (30,), "indirect", ()),
        )
        out2 = render_region_skeleton(cfg, span2, 0, rows2)
        self.assertIn("theorem loop0_dowhile", out2)
        self.assertNotIn("hAfter0", out2)


    def test_timed_fall_block(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.encodings import Row
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        span = Span("DemoTimed", "demo_timed", 3, 3, "T", "t", "")
        rows = (
            Row(0xA9402408, "ldp", (1, 0, 9, 0, 8), "next", (1,)),
            Row(0xF100051F, "subsImm", (1, 31, 8, 1, 0), "next", (2,)),
            Row(0xD65F03C0, "ret", (30,), "indirect", ()),
        )
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("theorem block0Prefix ", lean)
        self.assertIn("def block0State ", lean)
        self.assertIn("(hj : 0 < j) (hb : j ≤ 2)", lean)
        self.assertIn("theorem block0Timed ", lean)
        self.assertIn("Timed 2 E", lean)
        self.assertIn("stepLdpXTimed ", lean)
        self.assertIn("stepSubsImmTimed ", lean)
        self.assertIn("Timed.prefixOfSteps", lean)
        self.assertIn("Timed.forget (block0Timed ", lean)
        self.assertIn("theorem block0 ", lean)


    def test_segmented_prefix(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.encodings import Row
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        span = Span("Long", "long", 100, 100, "T", "t", "")
        rows = [Row(0xF100051F, "subsImm", (1, 31, 8, 1, 0), "next", (i+1,))
                for i in range(99)]
        rows.append(Row(0xD65F03C0, "ret", (30,), "indirect", ()))
        lean = render_blocks(cfg, span, 0, rows)
        self.assertGreater(lean.count("private theorem block0_step"), 1)
        self.assertEqual(lean.count("stepSubsImmTimed "), 99)
        self.assertEqual(lean.count("theorem block0Prefix "), 1)
        self.assertIn("(hb : j ≤ 99)", lean)
        self.assertIn("Timed 99 E", lean)
        timed = lean.split("theorem block0Timed ", 1)[1].split(" :=", 1)[0]
        self.assertIn("(atSnap s₀ (block0_out ", timed)
        self.assertIn("Timed.forget (block0Timed ", lean)

    def test_bounded_state_matchers(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.encodings import Row
        from walk_gen.render import EmitConfig, Span

        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        for n in (128, 129, 256, 268):
            span = Span("Wide", "wide", n + 1, n + 1, "T", "t", "")
            rows = [Row(0xF100051F, "subsImm", (1, 31, 8, 1, 0), "next", (i+1,))
                    for i in range(n)]
            rows.append(Row(0xD65F03C0, "ret", (30,), "indirect", ()))
            lean = render_blocks(cfg, span, 0, rows)
            if n == 128:
                self.assertNotIn("block0StatePart", lean)
                continue
            self.assertEqual(lean.count("def block0StatePart"), (n + 127) // 128)
            for off in range(0, n, 128):
                name = f"block0StatePart{off}"
                part = lean.split("def " + name + " ", 1)[1].split("\n\n", 1)[0]
                size = min(128, n - off)
                self.assertIn("  | _ => (atState s₀ g sp fl V)", part)
                self.assertEqual(part.count("  | "), size + 1)
                self.assertIn(f"  | {size} => (atState s₀ (b0_g_{off + size} ", part)
                if off + size < n:
                    self.assertIn(f"if i ≤ {off + size} then {name} ", lean)
                self.assertIn(f"{name} s₀ base g sp fl V (i - {off})", lean)

    def test_emit_block_straight_and_loop(self):
        from walk_gen.emit_block import can_emit_blocks, render_blocks, split_basic_blocks
        from walk_gen.encodings import Row
        from walk_gen.render import EmitConfig, Span
        cfg = EmitConfig(ns="Test.Gen", import_prefix="Test.Gen")
        span = Span("DemoLoop", "demo_loop", 5, 5, "T", "t", "")
        rows = (
            Row((0xD1 << 24) | 0x43FF, "subImm", (1, 31, 31, 16, 0), "next", (1,)),
            Row((0x294 << 20) | 8, "ldp", (0, 0, 0, 0, 8), "next", (2,)),
            Row((0xF1 << 24) | 0x508, "subsImm", (1, 8, 8, 1, 0), "next", (3,)),
            Row((0x54 << 24) | (0xFF << 16) | 0xFFC1, "condBranch", (524286, 1), "branch", (1, 4)),
            Row((0xD65F << 16) | 0x03C0, "ret", (30,), "indirect", ()),
        )
        self.assertTrue(can_emit_blocks(rows))
        blks = split_basic_blocks(rows)
        self.assertEqual(len(blks), 2)
        self.assertEqual((blks[0].start, blks[0].end, blks[0].kind), (0, 1, "fall"))
        self.assertEqual((blks[1].start, blks[1].end, blks[1].kind, blks[1].branch_target), (1, 4, "condBranch", 1))
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("theorem block0 ", lean)
        self.assertIn("theorem block1_taken ", lean)
        self.assertIn("theorem block1_fall ", lean)
        self.assertIn("stepLdpWTimed ", lean)
        self.assertIn("stepSubsImmTimed ", lean)
        self.assertIn("theorem block1Prefix ", lean)
        self.assertIn("Contract.seq (Timed.forget (block1Timed ", lean)
        self.assertIn("stepBcond ", lean)
        # Rule 10: emitted Lean must never contain banned tactics or trust escapes.
        import re
        from walk_gen.emit_walk import render_region_skeleton, render_straight_walk
        from walk_gen.render import render_data, render_facts
        banned = (
            "bv_decide",
            "native_decide",
            "ofReduceBool",
            "sorry",
            "admit",
            "unsafe",
            "axiom",
            "implemented_by",
            "extern",
        )
        emitted = [
            render_data(cfg, span, 0, rows),
            render_facts(cfg, span, rows),
            render_region_skeleton(cfg, span, 0, rows),
            render_blocks(cfg, span, 0, rows),
            render_straight_walk(cfg, span, 0, rows[:2]),
        ]
        for text in emitted:
            for tok in banned:
                self.assertIsNone(
                    re.search(rf"\b{re.escape(tok)}\b", text),
                    f"Rule 10 violation: emitted Lean contains banned token {tok!r}",
                )


    def test_mixed_record_boundaries(self):
        from walk_gen.emit_block import render_blocks
        from walk_gen.render import EmitConfig, Span

        # Three ordinary stretches separated by single and adjacent barriers.
        mov, sb = 0xaa1f03e1, 0xd50330ff
        words = [mov, mov, sb, mov, sb, sb, mov, 0xd65f03c0]
        rows = [decode("env", i, w, encodings=ALL_ENCODINGS, allow_dit_sys=True)
                for i, w in enumerate(words)]
        cfg = EmitConfig(ns="Test.Env", import_prefix="Test.Env")
        span = Span("Env", "env", len(rows), len(rows), "T", "t", "")
        records = {}
        render_blocks(cfg, span, 0, rows, records=records)
        self.assertEqual(set(records), {f"EnvRecord0At{i}.lean" for i in (0, 3, 6)})
        for i, n in ((0, 2), (3, 1), (6, 1)):
            proof = records[f"EnvRecord0At{i}.lean"]
            self.assertIn(f"Recorded plan E P {n} a t", proof)
            self.assertIn("Block0Ok E s₀", proof)
            self.assertIn("∀ k ∈ nonSysIndices", proof)
            self.assertNotIn("stepSb", proof)

    def test_envelope_sys_and_stp_post_blocks(self):
        import re
        from walk_gen.emit_block import can_emit_blocks, render_blocks
        from walk_gen.encodings import decode
        from walk_gen.kernel_encodings import ALL_ENCODINGS
        from walk_gen.render import EmitConfig, Span
        # Representative ct_ecdsa_sign_envelope sequence:
        # mrs x16, dit; msr dit, #1; msr ssbs, #0; sb; bl 0;
        # stp xzr, xzr, [x1], #16; subs x2, x2, #16; b.ne -8;
        # msr dit, x16; msr ssbs, #1; sb; ret; sb (unreachable trailing)
        words = [
            0xd53b42b0,  # mrs x16, dit
            0xd503415f,  # msr dit, #1
            0xd503403f,  # msr ssbs, #0
            0xd50330ff,  # sb
            0x94000000,  # bl 0
            0xa8817c3f,  # stp xzr, xzr, [x1], #16
            0xf1004042,  # subs x2, x2, #16
            0x54ffffc1,  # b.ne -8
            0xd51b42b0,  # msr dit, x16
            0xd503413f,  # msr ssbs, #1
            0xd50330ff,  # sb
            0xd65f03c0,  # ret
            0xd50330ff,  # trailing sb after ret
        ]
        rows = [decode("env", i, w, encodings=ALL_ENCODINGS, allow_dit_sys=True) for i, w in enumerate(words)]
        self.assertTrue(can_emit_blocks(rows))
        cfg = EmitConfig(ns="Test.Env", import_prefix="Test.Env")
        span = Span("Env", "env", len(rows), len(rows), "T", "t", "")
        lean = render_blocks(cfg, span, 0, rows)
        self.assertIn("import CertiFFI.Card.Walk.OpStepSys", lean)
        self.assertIn("Region.SysContract", lean)
        self.assertIn("stepMrsDitSys ", lean)
        self.assertIn("stepMsrImmDitSys ", lean)
        self.assertIn("stepMsrImmSsbsSys ", lean)
        self.assertIn("stepSbSys ", lean)
        ordinary, requested = {}, {}
        render_blocks(cfg, span, 0, rows, records=ordinary)
        render_blocks(cfg, span, 0, rows, records=requested, segment_body=True)
        self.assertTrue(any("At" not in name for name in ordinary))
        self.assertEqual(ordinary, requested)
        isolated = {}
        render_blocks(cfg, span, 0, rows, records=isolated, segment_body=True, body_only=True)
        self.assertEqual(ordinary, isolated)
        self.assertIn("stepStpPostTimed ", lean)
        self.assertIn("stepMsrDitSys ", lean)
        for tok in ("bv_decide", "native_decide", "ofReduceBool", "sorry", "admit", "unsafe", "axiom"):
            self.assertIsNone(re.search(rf"\b{re.escape(tok)}\b", lean))

if __name__ == "__main__":
    unittest.main()
