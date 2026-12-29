# SPDX-License-Identifier: Apache-2.0
"""Proof sharing in Paths.lean. These tests only need decoded instructions."""
from dataclasses import replace
from types import SimpleNamespace
import unittest

from . import paths, states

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
