# SPDX-License-Identifier: Apache-2.0
"""Proof sharing in Paths.lean. These tests only need decoded instructions."""
from dataclasses import replace
from types import SimpleNamespace
import pathlib
import re
import unittest

from . import paths, states
from ..walk_gen.safety import word_checks

ADD, CBZ, RET = 0x8B010000, 0xB4000040, 0xD65F03C0   # CBZ X0, .+8


def source(words, **options):
    rows = tuple(paths.decode("input", i, w, paths.ENCODINGS) for i, w in enumerate(words))
    program = replace(paths.program(rows, [0]), edges_together=True, words_in_pieces=True, **options)
    return paths.certification.path_source(SimpleNamespace(rows=rows, name="f"), program)


class PathProofs(unittest.TestCase):
    def test_checked_literals_and_edges(self):
        text = source([ADD, CBZ, ADD, RET])
        self.assertIn("List (BitVec 32) := [0x8b010000, 0x8b010000]", text)
        self.assertIn("checkedWords.map listing.words = words_ok.words := by decide +kernel", text)
        self.assertIn("exact words_ok.all.1", text)
        self.assertIn("words_ok.all.2", text)

    def test_no_words_and_many_words(self):
        empty = source([CBZ, RET, RET])
        self.assertNotIn("words_ok", empty)
        self.assertIn("theorem edges_ok", empty)
        large = source([CBZ] + [ADD]*129 + [RET])
        self.assertIn("words_ok_2", large)
        self.assertNotIn("words_ok.all", large)

    def test_common_prefix_and_suffix(self):
        words = [ADD, ADD, CBZ, ADD, ADD, ADD, RET]
        text = source(words, short_context=True)
        self.assertEqual(text.count("have step0 :="), 1)
        self.assertEqual(text.count("after0.body l"), 2)
        self.assertEqual(text.count("after4.body l"), 2)
        self.assertEqual(states.lemmas(text), states.lemmas(source(words)))
        self.assertNotIn("after0.body l", source(words, short_context=True, separate=True))

    def test_both_outcomes_after_a_join(self):
        text = source([CBZ, ADD, CBZ, ADD, RET], short_context=True)
        self.assertEqual(text.count("after2.guard2.body l"), 2)
        self.assertEqual(text.count("after2.body l"), 2)

    def test_long_path(self):
        words = [ADD]*129 + [RET]
        text = source(words, short_context=True)
        self.assertIn("after120.body l", text)
        self.assertIn("RecordedContractN.seq", text)
        self.assertIn("word_continues 128 (checked 128 ", text)
        self.assertIn("words_ok.list, decoded", text)
        self.assertEqual(states.lemmas(text), states.lemmas(source(words)))
        short = source([ADD]*128 + [RET], short_context=True)
        self.assertNotIn("after0.body l", short)
        self.assertNotIn("theorem checked ", short)

    def test_a_long_path_with_an_immediate_keeps_the_fact_about_rd(self):
        for word, rule in (0x91001400, "AddGpr"), (0xd1001400, "SubGpr"), (0x9100c3ff, "AddSp"), (0xd100c3ff, "SubSp"):      # add/sub x0, x0, #5; add/sub sp, sp, #48
            text = source([word] + [ADD]*129 + [RET], short_context=True)
            step = text[text.index(f"step{rule}Timed good det"):]
            step = step[:step.index("obtain")]
            self.assertIn("(nextPC img 0) (by decide +kernel) (l.valid 0 (of_decide_eq_true rfl)).classified rfl", step)
        text = text[text.index("step1 := "):]
        self.assertIn("(nextPC img 1) (l.valid 1 (of_decide_eq_true rfl)).classified rfl", text[:text.index("obtain")])

    def test_the_rules_with_a_fact_about_rd_first_are_these(self):
        """The order of the facts in the library, for all rules with `x.Rd` directly behind the next address."""
        rules = (pathlib.Path(__file__).parents[2]/"CertiFFI/Card/Walk/OpStep.lean").read_text()
        found = re.findall(r"theorem step(\w+)Timed\b(?:(?!\ntheorem ).)*?\(\w+ : pc \+ 4#64 = nextPC\)\s+\(\w+ : (?:¬ )?x\.Rd\.toNat < 31\)", rules, re.S)
        self.assertEqual(set(found), word_checks.RD_FIRST)

    def test_long_with_gap(self):
        text = source([CBZ] + [ADD]*129 + [RET], short_context=True)
        self.assertIn("theorem checked128 (i : Nat) (h : i ∈ [129])", text)
        self.assertIn("word_noRaise 129 (checked128 129 ", text)
        self.assertNotIn("words_ok.list, decoded", text)

    def test_a_long_listing_is_proved_in_pieces(self):
        words = [0xd503201f] * 299 + [0xd65f03c0]
        rows = "(by simp) h (by decide +kernel)\n"
        text = ("module\npublic import A\n\ntheorem decoded : all = [w] := by\n  decide +kernel\n\ndef width (_ : Nat) : Nat := 1\nabbrev site := 0\n"
                "theorem loaded : p :=\n  " + rows)
        long = paths.in_pieces(text, words)
        for i in range(0, 300, 64):
            self.assertEqual(long.count(f"private theorem words_{i} : "), 1)
            self.assertEqual(long.count(f"private theorem rows_{i} : Layout.rowsIn listing width {i} {min(64, 300 - i)} = true"), 1)
        self.assertNotIn("aligned", long)
        self.assertNotIn(rows, long)
        self.assertIn("theorem decoded : all = [w] := Layout.words_of_wordsIn (c := 300) rfl ", long)
        self.assertLess(long.index("def width"), long.index("rows_0"))
        with self.assertRaises(ValueError):
            paths.in_pieces(text + rows, words)
