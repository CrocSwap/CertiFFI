# SPDX-License-Identifier: Apache-2.0
"""One check covers exactly the words that the step proofs ask about."""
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


if __name__ == "__main__":
    unittest.main()
