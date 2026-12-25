# SPDX-License-Identifier: Apache-2.0
"""Unit tests for tools/walk_gen/ct1.py and cross-check against TwoRunTable.lean (D2907 Stage C)."""

import json
import os
from pathlib import Path
import re
import sys
import tempfile
import unittest

_TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from walk_gen.cli import generate_from_listings
from walk_gen.ct1 import (
    DIT_TABLE_SHA256,
    DitRow,
    SEGREGATED_RULES,
    classify_word,
    generate_ct1_bundle,
    is_div_word,
    load_dit_table,
    render_ct1,
    render_ct1_bundle,
    render_ct1_from_words,
)
from walk_gen.encodings import decode
from walk_gen.render import EmitConfig, Span

TWORUN_LEAN = Path(__file__).resolve().parents[2] / "CertiFFI" / "Card" / "Walk" / "TwoRunTable.lean"
_TRACKED_DIT_TSV = Path(__file__).resolve().parents[1] / "ct_kernel" / "dit-narrow-signed-d2892.tsv"
_DEFAULT_DIT_TSV = Path(
    os.environ.get(
        "DIT_TABLE_TSV",
        str(_TRACKED_DIT_TSV) if _TRACKED_DIT_TSV.is_file() else "/tmp/isc-entry-d2903/dit-narrow-signed-d2892.tsv",
    )
)


def _dit_rows_from_lean() -> tuple:
    """Fallback loader from tracked TwoRunTable.lean when ephemeral /tmp TSV is absent."""
    src = TWORUN_LEAN.read_text(encoding="utf-8")
    m = re.search(r"def ditRows : List DitRow := \[(.*?)\n\]", src, re.S)
    assert m is not None, "ditRows not found in TwoRunTable.lean"
    rows = []
    for line in m.group(1).splitlines():
        rm = re.search(
            r"⟨(\d+),\s*0x([0-9A-Fa-f]{8})#32,\s*0x([0-9A-Fa-f]{8})#32,\s*\.(\w+)⟩.*?--\s*\d+:\s*(.+)$",
            line,
        )
        if rm:
            rows.append(
                DitRow(
                    id=int(rm.group(1)),
                    form=rm.group(5).strip(),
                    mask=int(rm.group(2), 16),
                    value=int(rm.group(3), 16),
                )
            )
    assert len(rows) == 66, f"expected 66 ditRows in TwoRunTable.lean, got {len(rows)}"
    return tuple(rows)


class TestCT1(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if _DEFAULT_DIT_TSV.is_file():
            cls.dit_table = load_dit_table(_DEFAULT_DIT_TSV, expected_sha256=DIT_TABLE_SHA256)
            cls.has_tsv = True
        else:
            cls.dit_table = _dit_rows_from_lean()
            cls.has_tsv = False

    def test_dit_table_loaded_and_matches_lean(self):
        self.assertEqual(len(self.dit_table), 66)
        lean_src = TWORUN_LEAN.read_text(encoding="utf-8")
        self.assertIn(DIT_TABLE_SHA256, lean_src)
        lean_rows = _dit_rows_from_lean()
        self.assertEqual(len(lean_rows), 66)
        for row, lrow in zip(self.dit_table, lean_rows):
            self.assertEqual(row.id, lrow.id)
            self.assertEqual(row.mask, lrow.mask)
            self.assertEqual(row.value, lrow.value)

    def test_classify_positive_categories(self):
        # DIT ALU (ADD X0, X1, X2 -> row 7)
        c_add = classify_word(0x8B020020, self.dit_table, tag="addShift")
        self.assertEqual(c_add.category, "dit")
        self.assertEqual(c_add.dit_row_id, 7)
        # DIT LDP 64-bit (LDP X2, X3, [X1, #8] -> row 1)
        c_ldp = classify_word(0xA9408C22, self.dit_table, tag="ldp")
        self.assertEqual(c_ldp.category, "dit")
        self.assertEqual(c_ldp.dit_row_id, 1)
        # publicConst (64-bit & 32-bit valid MOVZ/MOVN/MOVK)
        for w in (0xD2800023, 0x52800023, 0x92800023, ((0x12A << 20) | 0x23), 0xF2A00023, 0x72A00023):
            c_const = classify_word(w, self.dit_table)
            self.assertEqual(c_const.category, "publicConst")
        # publicAddr (ADRP X0, #0; ADR X0, #0)
        for w in (0x90000000, (0x10 << 24)):
            c_addr = classify_word(w, self.dit_table)
            self.assertEqual(c_addr.category, "publicAddr")
        # control (RET X30)
        c_ret = classify_word(0xD65F03C0, self.dit_table, tag="ret")
        self.assertEqual(c_ret.category, "control")
        # envelope (MRS/MSR DIT, MSR DIT #0/#1, MRS/MSR SSBS, MSR SSBS #0/#1, SB)
        for w in (
            0xD53B42B0, 0xD51B42B0, 0xD503405F, 0xD503415F,
            0xD53B42D0, 0xD51B42D0, 0xD503403F, 0xD503413F,
            0xD50330FF,
        ):
            c_env = classify_word(w, self.dit_table)
            self.assertEqual(c_env.category, "envelope")

    def test_fail_closed_disallowed_and_undef_words(self):
        disallowed = [
            # SVE / SME / variable-latency / non-DIT
            ("SVE ADD", (0x042 << 20)),
            ("SME SMSTART", 0xD503477F),
            ("SME FMOPA (V2)", 0x80800000),
            ("UDIV X0, X1, X2", 0x9AC20820),
            ("SDIV X0, X1, X2", 0x9AC20C20),
            ("UDIV W0, W1, W2", 0x1AC20820),
            ("SDIV W0, W1, W2", 0x1AC20C20),
            ("MRS X0, TPIDR_EL0", 0xD53BD040),
            ("LDRH W0, [X1]", 0x79400020),
            ("STRH W0, [X1]", 0x79000020),
            ("LDR X0, [X1, X2]", 0xF8626820),
            ("ANDS X0, X1, #1", 0xF2400020),
            ("RBIT X0, X1", 0xDAC00020),
            ("ASRV X0, X1, X2", 0x9AC22820),
            ("FP FADD D0, D1, D2", 0x1E622820),
            # R2 HIGH-1: bogus unallocated PSTATE op2=5 & reserved MSR DIT #2
            ("Bogus PSTATE op2=5 (0xD50341BF)", 0xD50341BF),
            ("MSR DIT #2 (reserved imm)", 0xD503425F),
            ("MSR SSBS #2 (reserved imm)", 0xD503423F),
            # R2 MED-1: arbitrary indirect RET X0 (non-X30)
            ("RET X0 (non-X30)", 0xD65F0000),
            # R1 HIGH-1: UNDEF 32-bit MoveWide with hw>=2
            ("UNDEF MOVZ32 hw=2", 0x52C00000),
            ("UNDEF MOVN32 hw=2", (0x12C << 20)),
            ("UNDEF MOVK32 hw=2", 0x72C00000),
            # R2 HIGH-2: UNDEF / CONSTRAINED-UNPREDICTABLE sub-encodings inside DIT rows
            ("UNDEF ADD shift=11", 0x8BC10000),
            ("UNDEF ORR32 imm6[5]=1", 0x2A018000),
            ("UNDEF ADD-ext imm3=5", 0x8B211400),
            ("UNDEF AND-imm64 N=0 imms=0x3F", 0x9200FC00),
            ("UNDEF AND-imm32 N=0 imms=0x1F", (0x120 << 20) | 0x7C00),
            ("CU LDP X0, X0, [X1]", 0xA9400020),
            ("CU LDP post X1, X2, [X1], #16", 0xA8C10821),
            ("CU STP pre X1, X2, [X1, #-16]!", 0xA9BF0821),
            ("CU LDR post X1, [X1], #8", 0xF8408421),
        ]
        for label, w in disallowed:
            with self.subTest(label=label, word=f"{w:#010x}"):
                with self.assertRaises(ValueError):
                    classify_word(w, self.dit_table)

    def test_div_words(self):
        for w in (0x1AC20820, 0x9AC20820, 0x1AC20C20, 0x9AC20C20):  # UDIV, SDIV; W and X
            with self.subTest(word=f"{w:#010x}"):
                self.assertTrue(is_div_word(w))
                with self.assertRaisesRegex(ValueError, "UDIV/SDIV"):
                    classify_word(w, self.dit_table)
        self.assertFalse(is_div_word(0x9AC22020))  # LSLV X0, X1, X2

    def test_digest_mismatch_fails_closed(self):
        if self.has_tsv:
            with self.assertRaises(ValueError):
                load_dit_table(_DEFAULT_DIT_TSV, expected_sha256="0" * 64)

    def test_render_ct1_emits_valid_module(self):
        words = [0x8B020020, 0xD2800023, 0xD65F03C0]
        rows = tuple(decode("sample_fn", i, w) for i, w in enumerate(words))
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        span = Span("SampleFn", "sample_fn", len(rows), len(rows), "SampleFnText", "sample_fn", "")
        out = render_ct1(cfg, span, rows, self.dit_table)
        self.assertIn("public import CertiFFI.Test.Walk.SampleFn", out)
        self.assertIn("public import CertiFFI.Test.Walk.SampleFnFacts", out)
        self.assertIn("public import CertiFFI.Card.Walk.TwoRunTable", out)
        self.assertIn("some (.dit 7)", out)
        self.assertIn("some .publicConst", out)
        self.assertIn("some .control", out)
        self.assertIn("theorem ct1_rules_ok", out)
        self.assertIn("ct1ListingSpec_of_valid_and_ruleIndices", out)
        self.assertIn("(facts hi).toValidAt", out)
        self.assertIn("theorem ct1_no_svesme_v2", out)
        self.assertIn("theorem ct1_no_fpsimd", out)
        self.assertIn("theorem ct1_ct0V_of_stepPairs", out)
        self.assertIn(DIT_TABLE_SHA256, out)

    def test_render_ct1_rejects_inadmissible_listing(self):
        words = [0x79400020, 0xD65F03C0]
        rows = tuple(decode("bad_fn", i, w) for i, w in enumerate(words))
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        span = Span("BadFn", "bad_fn", len(rows), len(rows), "BadFnText", "bad_fn", "")
        with self.assertRaises(ValueError):
            render_ct1(cfg, span, rows, self.dit_table)

    def test_render_ct1_from_words_and_bundle(self):
        cfg = EmitConfig(ns="CertiFFI.Test.Walk", import_prefix="CertiFFI.Test.Walk")
        s1 = Span("FnOne", "fn_one", 2, 2, "FnOneText", "fn_one", "")
        s2 = Span("FnTwo", "fn_two", 3, 3, "FnTwoText", "fn_two", "")
        out1 = render_ct1_from_words(cfg, s1, [0x8B020020, 0xD65F03C0], self.dit_table)
        self.assertIn("theorem ct1_spec", out1)
        bundle = render_ct1_bundle(cfg, "AllSampleCT1", [s1, s2])
        self.assertIn("public import CertiFFI.Test.Walk.FnOneCT1", bundle)
        self.assertIn("public import CertiFFI.Test.Walk.FnTwoCT1", bundle)
        self.assertIn("public import CertiFFI.Card.Walk.CT1Lift", bundle)
        self.assertIn("theorem all_ct1_cert : CertiFFI.Card.Walk.CT1Lift.CT1KernelCert allListings", bundle)
        self.assertIn("ct1KernelCert_cons", bundle)
        self.assertIn("ct1KernelCert_nil", bundle)

    def test_generate_ct1_bundle_from_listings_json(self):
        sample = {
            "functions": [
                {
                    "name": "sample_add",
                    "start_addr": 0,
                    "words": [{"word": 0x8B020020}, {"word": 0xD65F03C0}],
                },
                {
                    "name": "sample_env",
                    "start_addr": 16,
                    "words": [
                        {"word": 0xD53B42B0},
                        {"word": 0xD503415F},
                        {"word": 0xD503403F},
                        {"word": 0xD50330FF},
                        {"word": 0xD65F03C0},
                    ],
                },
            ]
        }
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "listings.json"
            lp.write_text(json.dumps(sample), encoding="utf-8")
            out_dir = Path(td) / "out"
            res = generate_ct1_bundle(
                lp, out_dir, "CertiFFI.Test.Walk", "CertiFFI.Test.Walk",
                self.dit_table, bundle_name="AllSampleCT1",
            )
            self.assertEqual(res["function_count"], 2)
            self.assertEqual(res["total_words"], 7)
            self.assertEqual(res["counts"]["dit"], 1)
            self.assertEqual(res["counts"]["envelope"], 4)
            self.assertEqual(res["counts"]["control"], 2)
            self.assertTrue((out_dir / "SampleAddCT1.lean").is_file())
            self.assertTrue((out_dir / "SampleEnvCT1.lean").is_file())
            self.assertTrue((out_dir / "AllSampleCT1.lean").is_file())

    def test_cli_generate_from_listings_with_dit_table(self):
        sample = {
            "functions": [
                {
                    "name": "sample_add",
                    "start_addr": 0,
                    "words": [{"word": 0x8B020020}, {"word": 0xD65F03C0}],
                },
                {
                    "name": "sample_env",
                    "start_addr": 16,
                    "words": [
                        {"word": 0xD53B42B0},
                        {"word": 0xD503415F},
                        {"word": 0xD503403F},
                        {"word": 0xD50330FF},
                        {"word": 0xD65F03C0},
                    ],
                },
            ]
        }
        with tempfile.TemporaryDirectory() as td:
            lp = Path(td) / "listings.json"
            lp.write_text(json.dumps(sample), encoding="utf-8")
            out_dir = Path(td) / "out"
            gen, skipped = generate_from_listings(
                lp, out_dir, "CertiFFI.Test.Walk", "CertiFFI.Test.Walk",
                dit_table=self.dit_table, bundle_name="AllCliCT1",
            )
            self.assertEqual(len(gen), 2)
            self.assertEqual(len(skipped), 0)
            ct1_src = (out_dir / "SampleAddCT1.lean").read_text(encoding="utf-8")
            self.assertIn("theorem ct1_text_ok", ct1_src)
            self.assertIn("Listing.Text.valid ct1_text_ok hi", ct1_src)
            self.assertTrue((out_dir / "SampleEnvCT1.lean").is_file())
            self.assertTrue((out_dir / "AllCliCT1.lean").is_file())


if __name__ == "__main__":
    unittest.main()
