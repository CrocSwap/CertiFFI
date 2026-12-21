# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/walk_gen/ct0.py relational CT0 emitter (D2934)."""

import json
from pathlib import Path
import sys
import tempfile
import unittest

_TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from walk_gen.ct0 import generate_ct0_from_listings, render_ct0, render_ct0_region, render_ct0_straight
from walk_gen.encodings import decode
from walk_gen.kernel_encodings import ALL_ENCODINGS
from walk_gen.render import EmitConfig, Span


class TestCT0(unittest.TestCase):
    def test_render_ct0_straight_emits_rel_and_lockstep(self):
        words = [0x8B020020, 0xAA0103E0, 0xD65F03C0]
        rows = tuple(decode("sample_straight", i, w, encodings=ALL_ENCODINGS) for i, w in enumerate(words))
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        span = Span("SampleStraight", "sample_straight", len(rows), len(rows), "SampleStraightText", "sample_straight", "")
        out = render_ct0(cfg, span, 0, rows)
        self.assertIn("public import CertiFFI.Card.Walk.RegionRelLoop", out)
        self.assertIn("theorem ct0_rel_walk", out)
        self.assertIn("def ct0_lockstep_walk", out)
        self.assertIn("theorem ct0_claimV_walk", out)
        self.assertIn("relContract_chain", out)
        self.assertIn("LockstepCert.chain", out)

    def test_render_ct0_unguarded_serial_loop(self):
        # Simple 1-loop do-while: sub sp, mov x1, loop: stp post, subs, b.ne -2, add sp, ret
        words = [
            0xD14007FF,  # sub sp, sp, #4096
            0x910003E1,  # mov x1, sp
            0xA8817C3F,  # stp xzr, xzr, [x1], #16  (idx 2 = head)
            0xF1004042,  # subs x2, x2, #16
            0x54FFFFC1,  # b.ne -2 -> idx 2          (idx 4 = latch)
            0x914007FF,  # add sp, sp, #4096         (idx 5 = exit)
            0xD65F03C0,  # ret                       (idx 6)
        ]
        rows = tuple(decode("sample_loop", i, w, encodings=ALL_ENCODINGS) for i, w in enumerate(words))
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        span = Span("SampleLoop", "sample_loop", len(rows), len(rows), "SampleLoopText", "sample_loop", "")
        out = render_ct0(cfg, span, 0, rows)
        self.assertIn("abbrev loop0Head : Nat := 2", out)
        self.assertIn("abbrev loop0Latch : Nat := 4", out)
        self.assertIn("theorem ct0_rel_region", out)
        self.assertIn("relContract_dowhile", out)
        self.assertIn("def ct0_lockstep_region", out)
        self.assertIn("LockstepCert.dowhile", out)

    def test_render_ct0_guarded_loop(self):
        # Guard cbz x0 -> idx 5 (exit); loop head idx 2, latch idx 4 -> idx 2
        words = [
            0xB40000A0,  # cbz x0, +5 -> idx 5 (guard)
            0x910003E1,  # mov x1, sp
            0xA8817C3F,  # stp xzr, xzr, [x1], #16  (head 2)
            0xF1004042,  # subs x2, x2, #16
            0x54FFFFC1,  # b.ne -2 -> idx 2          (latch 4)
            0xD65F03C0,  # ret                       (exit/merge 5)
        ]
        rows = tuple(decode("sample_guarded", i, w, encodings=ALL_ENCODINGS) for i, w in enumerate(words))
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        span = Span("SampleGuarded", "sample_guarded", len(rows), len(rows), "SampleGuardedText", "sample_guarded", "")
        out = render_ct0_region(cfg, span, 0, rows)
        self.assertIn("abbrev loop0Guard : Nat := 0", out)
        self.assertIn("abbrev loop0Merge : Nat := 5", out)
        self.assertIn("relContract_guarded_loop", out)
        self.assertIn("hPubSkip0", out)

    def test_generate_ct0_from_listings(self):
        sample = {
            "functions": [
                {
                    "name": "fn_straight",
                    "start_addr": 0,
                    "words": [{"word": 0x8B020020}, {"word": 0xD65F03C0}],
                },
                {
                    "name": "fn_loop",
                    "start_addr": 16,
                    "words": [
                        {"word": 0xD14007FF},
                        {"word": 0xA8817C3F},
                        {"word": 0xF1004042},
                        {"word": 0x54FFFFC1},
                        {"word": 0xD65F03C0},
                    ],
                },
            ]
        }
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "listings.json"
            lp.write_text(json.dumps(sample), encoding="utf-8")
            out_dir = Path(td) / "out"
            res = generate_ct0_from_listings(
                lp, out_dir, "CertiFFI.Test.Walk", "CertiFFI.Test.Walk"
            )
            self.assertEqual(res["generated_count"], 2)
            self.assertEqual(res["straight_line"], 1)
            self.assertEqual(res["public_loop"], 1)
            self.assertTrue((out_dir / "FnStraightCT0.lean").is_file())
            self.assertTrue((out_dir / "FnLoopCT0.lean").is_file())
            self.assertTrue((out_dir / "AllCT0.lean").is_file())
            banned = ("bv_decide", "native_decide", "ofReduceBool", "sorry", "admit", "unsafe", "axiom")
            for fname in ("FnStraightCT0.lean", "FnLoopCT0.lean", "AllCT0.lean"):
                src = (out_dir / fname).read_text(encoding="utf-8")
                for tok in banned:
                    self.assertNotIn(tok, src, f"Rule 10 banned token {tok!r} in {fname}")


if __name__ == "__main__":
    unittest.main()
