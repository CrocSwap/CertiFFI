# SPDX-License-Identifier: Apache-2.0
"""One check covers exactly the words that the step proofs ask about."""
from dataclasses import replace
import re
import unittest

from ..compose_cases import listing
from . import word_checks
from .compose import compose
from .compose_listing import emit


class WordChecksTest(unittest.TestCase):
    def straight(self, *middle):
        return compose(listing(*middle, ("ret", 30)))

    def test_listed_words_are_the_ones_asked_for(self):
        text = emit(self.straight(("addImm", 1, 0, 0, 1, 0), ("nop",), ("addImm", 1, 0, 1, 2, 0)), "Words")
        self.assertIn("abbrev checkedWords : List Nat := [0, 2]", text)
        self.assertEqual({int(i) for i in re.findall(r"\(word_continues (\d+) ", text)}, {0, 2})
        self.assertEqual({int(i) for i in re.findall(r"\(word_noRaise (\d+) ", text)}, {0, 2})
        self.assertEqual(text.count("theorem words_ok "), 1)

    def test_no_word_is_checked_alone(self):
        text = emit(self.straight(("addImm", 1, 0, 0, 1, 0), ("ldrU", 1, 1, 0, 2)), "Words")
        self.assertNotIn("continues_of_ok", text)

    def test_nothing_to_check(self):
        self.assertEqual(word_checks.theorems(self.straight(("nop",))), "")

    def test_many_words_in_pieces(self):
        # Only tools.open_door: one kernel check for each PIECE words. What `words_ok` says, and every other line, stays.
        one, several = (lambda n: word_checks.lemmas(list(range(n)))), (lambda n: word_checks.lemmas(list(range(n)), True))
        most, size = word_checks.MOST, word_checks.PIECE
        self.assertEqual(several(most), one(most))
        for n in (most + 1, 3 * size, 3 * size + 1, 299):
            text, whole, count = several(n), one(n), -(-n // size)
            says = whole[whole.index("theorem words_ok :"):whole.index(" by\n  decide +kernel")]
            self.assertIn(says, text)
            self.assertEqual(text[text.index("\ntheorem word_continues "):], whole[whole.index("\ntheorem word_continues "):])
            self.assertEqual(text[:text.index("\ntheorem ")], whole[:whole.index("\ntheorem ")])
            self.assertEqual(re.findall(r"^theorem words_ok_(\d+) : \(\(checkedWords\.drop \(64 \* (\d+)\)\)\.take 64\)\.all ", text, re.M),
                             [(str(k), str(k)) for k in range(count)])
            self.assertEqual(re.findall(r"^    \| (\d+), _ => words_ok_(\d+)$", text, re.M), [(str(k), str(k)) for k in range(count)])
            self.assertIn(f"  words_of_pieces _ _ {count} (by decide +kernel) fun\n", text)
            self.assertIn(f"    | k + {count}, h => absurd h (by omega)\n", text)

    def test_the_writer_of_certificates_never_cuts(self):
        program = self.straight(*[("addImm", 1, 0, 0, 1, 0)] * (word_checks.MOST + 1))
        self.assertFalse(program.words_in_pieces)
        self.assertNotIn("words_ok_0", word_checks.theorems(program))
        self.assertIn("theorem words_ok_2 ", word_checks.theorems(replace(program, words_in_pieces=True)))


if __name__ == "__main__":
    unittest.main()
