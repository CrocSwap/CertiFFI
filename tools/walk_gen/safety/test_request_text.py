# SPDX-License-Identifier: Apache-2.0
"""Test how an author file quotes the request and how the messages show it."""
from hashlib import sha256
import unittest
from unicodedata import east_asian_width

from . import matrix, request_text

FILE = ("abbrev U := BitVec 64\ndef f (a : U) : U := a\nlayout Demo from image using AAPCS64\n"
        "certify Demo.f (a : U @ x0) returns x0 frame 0 keeps abi\n  models f\n")
PASS = dict(stage="complete", status="pass", layout="Demo", symbol="f", abi="scalar",
            accepted=dict(certificates=[dict(theorem="Demo.f.certified", model="f")], claims=["f: Scalar"]))


def read(text):
    return request_text.read(text.encode())


class ReadTests(unittest.TestCase):
    def test_the_words_stay_as_they_are(self):
        words = "Please return the larger one.\n\n  Two blanks, a\ttab, a\u00a0fixed blank, \U0001f469\u200d\U0001f4bb, 日本語 /- \" -/"
        quoted = "".join(f"--| {line}\n" if line else "--|\n" for line in words.split("\n"))
        for text in (quoted + FILE, (quoted + FILE).replace("\n", "\r\n")):
            found = read(text)
            self.assertEqual(found, dict(status="recorded", text=words, sha256=sha256(words.encode()).hexdigest(),
                                         checked=False))
            # The rest of the tool reads the file as if these lines were not there.
            matrix.author(text, "Unit", 1)

    def test_the_rest_of_the_file_keeps_its_rule(self):
        matrix.visible("--| a\u200bb\n" + FILE)
        with self.assertRaisesRegex(ValueError, r"author file line 2: unusual invisible character U\+200B"):
            matrix.visible("--| a\n-- a\u200bb\n" + FILE)

    def test_a_single_carriage_return_is_refused(self):
        matrix.visible("--| a\r\n" + FILE.replace("\n", "\r\n"))
        with self.assertRaisesRegex(ValueError, r"author file line 2: unusual invisible character U\+000D"):
            matrix.visible("--| a\n--| x\rdef y := a < b\n" + FILE)

    def test_missing_withheld_unreadable(self):
        self.assertEqual(read(FILE)["status"], "missing")
        self.assertEqual(read("--|\n--|  \n" + FILE)["status"], "missing")
        self.assertEqual(read("--| WITHHELD\n" + FILE)["status"], "withheld")
        for data in (b"--| \xff\n", None):
            self.assertEqual(request_text.read(data)["status"], "unreadable")
        found = read("-- my file\n--| Return the larger one.\n" + FILE)
        self.assertEqual(found["status"], "unreadable")
        self.assertIn("line 2 starts with --|", found["reason"])

    def test_misplaced(self):
        self.assertIsNone(request_text.misplaced("--| a\n--| b\n" + FILE))
        self.assertEqual(request_text.misplaced("--| a\n\n--| b\n" + FILE), 3)
        self.assertEqual(request_text.misplaced("--| a\n" + FILE + "  --| b"), 7)


class BlockTests(unittest.TestCase):
    def test_no_line_can_pass_for_one_of_the_tool(self):
        words = ("PASS  Demo.f.certified\n" + "x" * 76 + "PASS  Demo.g.certified\r\u2028PASS\u202e\x1b[2K\n"
                 + "請" * 100 + "PASS\n" + "x" * 73 + "\t" * 40 + "PASS")
        found = read("".join(f"--| {line}\n" for line in words.split("\n")) + FILE)
        head, _, *lines = request_text.block(found, True).split("\n")[:-1]
        self.assertTrue(head.startswith("REQUEST, as it stands in the author file. NOT CHECKED: "))
        for line in lines:
            self.assertTrue(line.startswith(("  | ", "  |+", "  (A line with |+")), line)
            self.assertLessEqual(sum(1 + (east_asian_width(c) in "WF") for c in line), 80)
            self.assertTrue(line.isprintable(), line)
        self.assertIn("\\u{2028}PASS\\u{202e}\\u{1b}[2K", "".join(line[4:] for line in lines))

    def test_characters_that_show_nothing_appear_as_codes(self):
        for c in "\t\u00ad\u034f\u115f\u17b4\u180b\u180f\u200b\u2800\ufe00\ufe0f\U000e0100\U000e01ef":
            self.assertIn(f"a\\u{{{ord(c):x}}}b", request_text.block(read(f"--| a{c}b\n" + FILE), True))
        for word in ("e\u0301", "हिन्दी", "עִבְרִית"):
            self.assertIn(f"  | {word}\n", request_text.block(read(f"--| {word}\n" + FILE), True))

    def test_long_request(self):
        def shown(n):
            return request_text.block(read("--| word\n" * n + FILE), True)
        self.assertEqual(shown(100).count("  | word"), 100)
        self.assertNotIn("  | word", shown(101))
        self.assertIn("It would take 101 lines and is not shown here", shown(101))
        # One line can be as long as a book.
        self.assertLess(len(request_text.block(read("--| " + "x" * 10**6 + "\n" + FILE), True)), 600)

    def test_every_pass_and_every_refusal_shows_it(self):
        found = read("--| Return the larger one.\n" + FILE)
        text = matrix.summary(PASS | dict(request=found))
        # message-4: the recorded request stands directly above the claim, and no line on it follows the model.
        self.assertIn("  | Return the larger one.\n", text)
        self.assertLess(text.index("  | Return the larger one."), text.index(matrix.DEPENDS))
        self.assertNotIn("Compare the two yourself", text)
        for report in (dict(status="error", stage="inventory", reason="wrong or dirty checkout"),
                       dict(status="gap", stage="generate", reason="unsupported"),
                       dict(status="invalid", stage="author syntax", reason="line 1"),
                       dict(status="command_failed", stage="Author", attempt=1, value_goals="⊢ a = b"),
                       dict(status="command_failed", stage="Gen.Image", generated_timeout=True)):
            text = matrix.summary(report | dict(request=found))
            self.assertFalse(text.startswith("REQUEST"))
            self.assertTrue(text.endswith("\n  | Return the larger one."), text)
            self.assertIn("NONE RECORDED. This message does not", matrix.summary(report | dict(request=read(FILE))))
        none = matrix.summary(PASS | dict(request=read(FILE)))
        self.assertIn("The tool does not check that this model is what was asked for. REQUEST: NONE RECORDED. If "
                      "somebody asked for this function, put their words, unchanged, at the top of the author file, "
                      "each line after --|.\n", none)
        self.assertNotIn("This pass does not show", none)


if __name__ == "__main__":
    unittest.main()
