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
