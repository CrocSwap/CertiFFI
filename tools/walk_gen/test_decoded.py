# SPDX-License-Identifier: Apache-2.0
"""One lazy decode per linked symbol, with standalone selection and diagnostics."""

import sys
import tempfile
import unittest
from dataclasses import FrozenInstanceError
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen import decoded
from walk_gen.cli import generate_from_listings
from walk_gen.ct0_route import listings
from walk_gen.ct0 import generate_ct0_from_listings
from walk_gen.decoded import Listings
from walk_gen.encodings import decode


RET = 0xD65F03C0
LOOP = (0x71000463, 0x38401424, 0x38001444, 0x54FFFFA1, RET)


def function(name, *words):
    return {"name": name, "start_addr": 0, "words": [{"word": word} for word in words]}


class TestDecoded(unittest.TestCase):
    def test_branch_protection_is_named(self):
        # The words are those of the GNU assembler for these names.
        names = {0xD503233F: "paciasp", 0xD503237F: "pacibsp", 0xD50323BF: "autiasp", 0xD50323FF: "autibsp", 0xD65F0BFF: "retaa",
                 0xD65F0FFF: "retab", 0xD503241F: "bti", 0xD503245F: "bti c", 0xD503249F: "bti j", 0xD50324DF: "bti jc"}
        for word, name in names.items():
            for dit in (False, True):
                with self.subTest(name), self.assertRaisesRegex(ValueError, f"^instruction 2 of f is {name}, which the compiler adds"):
                    decode("f", 2, word, allow_dit_sys=dit)
            for near in {word ^ 0x20, word ^ 0x40, word ^ 0x400} - set(names):         # All others keep the old message.
                with self.subTest(hex(near)), self.assertRaisesRegex(ValueError, f"walker form at f\\[0\\] {near:#010x}$"):
                    decode("f", 0, near)

    def test_immutable_rows_and_edges_within_one_run(self):
        fn = function("copy", *LOOP)
        data = {"functions": [fn]}
        run = Listings(data)
        result = run.decoded(fn)
        self.assertIs(result, run.decoded(fn))
        self.assertIsNot(result, Listings(data).decoded(fn))
        self.assertEqual(result.loops, ((0, 3),))
        self.assertFalse(result.straight)
        with self.assertRaises(FrozenInstanceError):
            result.rows[0].word = 0
        with self.assertRaises(TypeError):
            result.loops[0] = (0, 2)

    def test_register_transfers_are_listing_only(self):
        from walk_gen.emit_block import can_emit_blocks, split_basic_blocks
        from walk_gen.encodings import target_gaps
        from walk_gen.render import flow, operand

        for rn in range(32):
            fn = function("dispatch", 0xD61F0000 | rn << 5, 0xD63F0000 | rn << 5, RET)
            run = Listings({"functions": [fn]})
            data = run.decoded(fn)
            self.assertFalse(data.straight)
            br, blr, ret = data.rows
            self.assertEqual((operand(br), flow(br)), (f".br ⟨{rn}⟩", f".jumpReg {rn}"))
            self.assertEqual((operand(blr), flow(blr)), (f".blr ⟨{rn}⟩", f".callReg {rn} 2"))
            self.assertEqual(flow(ret), ".indirect 30")
            self.assertEqual((br.targets, blr.targets), ((), ()))
            self.assertEqual((br.link, blr.link), (None, 2))
            self.assertEqual(len(target_gaps(data.rows)), 2)
            for rows in ((br,), (blr,), data.rows):
                self.assertFalse(can_emit_blocks(rows))
                with self.assertRaisesRegex(ValueError, "open target-set gap"):
                    split_basic_blocks(rows)
            with self.assertRaisesRegex(ValueError, r"BR\[0\].*BLR\[1\].*resume 2"):
                listings(run)
        with tempfile.TemporaryDirectory() as tmp:
            generated, skipped = generate_from_listings(run, Path(tmp), "Demo", "Demo", skip_unknown=True)
            self.assertEqual(generated, [])
            self.assertIn("open target-set gap", skipped[0][1])
            with self.assertRaisesRegex(ValueError, "open target-set gap"):
                generate_ct0_from_listings(run, tmp, "Demo", "Demo")
            self.assertFalse(list(Path(tmp).iterdir()))
            generated, skipped = generate_from_listings(
                run, Path(tmp), "Demo", "Demo", listings_only=True, emit_facts=False)
            self.assertEqual(skipped, [])
            self.assertEqual(generated[0]["kind"], "listing")
            self.assertEqual([p.name for p in Path(tmp).iterdir()], ["Dispatch.lean"])
            listing = (Path(tmp) / "Dispatch.lean").read_text()
            self.assertIn(".jumpReg 31", listing)
            self.assertIn(".callReg 31 2", listing)
            with self.assertRaisesRegex(ValueError, "open target-set gap"):
                generate_from_listings(run, Path(tmp), "Demo", "Demo", listings_only=True,
                                       emit_blocks=True)

    def test_same_name_different_words(self):
        first = function("copy", 0xD50330FF, RET)
        second = function("copy", 0x14000001, RET)
        run = Listings({"functions": [first, second]})
        straight = run.decoded(first)
        self.assertTrue(straight.straight)
        self.assertEqual(straight.rows[0].tag, "sb")
        forward = run.decoded(second)
        self.assertEqual(forward.loops, ())
        self.assertFalse(forward.straight)
        second["words"][0]["word"] = 0xFFFFFFFF
        with self.assertRaisesRegex(ValueError, r"copy\[0\] 0xffffffff"):
            run.decoded(second)

    def test_kernel_dit_setting_does_not_change_the_strict_decoder(self):
        fn = function("dit", 0xD53B42A0, RET)
        run = Listings({"functions": [fn]})
        self.assertEqual(run.decoded(fn).rows[0].tag, "mrs")
        with self.assertRaisesRegex(ValueError, "unsupported system register"):
            decoded.decode("dit", 0, 0xD53B42A0)
        fn["words"][0]["word"] = 0xD53B42BF
        with self.assertRaisesRegex(ValueError, "unsupported system register"):
            run.decoded(fn)

    def test_shared_walk_ct0_and_route(self):
        fn = function("copy", *LOOP)
        run = Listings({"functions": [fn]})
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(decoded, "decode", wraps=decoded.decode) as decode, \
                patch.object(decoded, "detect_back_edges", wraps=decoded.detect_back_edges) as edges:
            generated, skipped = generate_from_listings(run, Path(tmp), "Demo", "Demo")
            self.assertFalse(skipped)
            self.assertEqual(generated[0]["loops"], 1)
            summary = generate_ct0_from_listings(run, tmp, "Demo", "Demo")
            self.assertEqual(summary["public_loop"], 1)
            self.assertIs(listings(run)["copy"].rows, run.decoded(fn).rows)
            self.assertEqual(decode.call_count, len(LOOP))
            self.assertEqual(edges.call_count, 1)

    def test_walk_skip_does_not_suppress_strict_failure(self):
        bad = function("unknown", 0xFFFFFFFF)
        run = Listings({"functions": [bad]})
        with tempfile.TemporaryDirectory() as tmp:
            generated, skipped = generate_from_listings(run, Path(tmp), "Demo", "Demo", skip_unknown=True)
            self.assertEqual(generated, [])
            self.assertEqual(skipped, [("unknown", "unsupported or ambiguous walker form at unknown[0] 0xffffffff")])
            with self.assertRaisesRegex(ValueError, "unsupported or ambiguous"):
                generate_ct0_from_listings(run, tmp, "Demo", "Demo")
            with self.assertRaisesRegex(ValueError, "unsupported or ambiguous"):
                listings(run)

    def test_route_still_checks_relocations_and_duplicates(self):
        caller = function("caller", 0x94000008, RET)
        callee = function("callee", RET)
        call = caller["words"][0]
        call["relocs"] = [{"type": "R_AARCH64_CALL26", "target": "callee"}]
        run = Listings({"functions": [caller, callee]})
        cached = run.decoded(caller)
        self.assertIs(listings(run)["caller"].rows, cached.rows)
        call["relocs"] = []
        with self.assertRaisesRegex(ValueError, "unlinked call"):
            listings(run)
        with self.assertRaisesRegex(ValueError, "duplicate symbol"):
            listings(Listings({"functions": [caller, caller]}))

    def test_ct0_only_skips_before_decoding(self):
        good, bad = function("copy", *LOOP), function("bad", 0xFFFFFFFF)
        run = Listings({"functions": [bad, good]})
        with tempfile.TemporaryDirectory() as tmp:
            with patch.object(decoded, "decode", wraps=decoded.decode) as decode:
                run.decoded(good)
                summary = generate_ct0_from_listings(run, tmp, "Demo", "Demo", only_symbols=["copy"])
                self.assertEqual(summary["public_loop"], 1)
                self.assertEqual(decode.call_count, len(LOOP))
            with self.assertRaisesRegex(ValueError, r"bad\[0\] 0xffffffff"):
                generate_ct0_from_listings(run, tmp, "Demo", "Demo")


if __name__ == "__main__":
    unittest.main()
