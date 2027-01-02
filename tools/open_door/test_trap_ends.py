# SPDX-License-Identifier: Apache-2.0
"""The words and numbers of --trap: a brk of the checked function as an end of the statement."""
import unittest

from tools.open_door import trap_ends

BRK, NOP = 0xd4207d00, 0xd503201f          # brk #1000


class TrapEnds(unittest.TestCase):
    code = (0x1000, [NOP, NOP, BRK, NOP, 0xd4200020])

    def test_wanted(self):
        one, two = trap_ends.wanted([4, 2], "f", self.code, before=1)
        self.assertEqual((one["start"], one["imm"], one["number"], one["trap"]), (0x1010, 1, 1, True))
        self.assertEqual((two["start"], two["imm"], two["number"]), (0x1008, 1000, 2))
        self.assertEqual(trap_ends.wanted([], "f", self.code), [])

    def test_wrong_numbers(self):
        for numbers, why in (([5], "has 5 instructions"), ([-1], "has 5 instructions"), ([1], "is no brk. Its word is 0xd503201f"), ([2, 2], "given twice")):
            with self.subTest(numbers), self.assertRaisesRegex(SystemExit, why):
                trap_ends.wanted(numbers, "f", self.code)

    def test_other_words_are_no_brk(self):
        for word in (0xd4400000, 0xd4000001, 0xd4200001, 0):     # hlt, svc, a reserved word, udf
            self.assertFalse(trap_ends.is_brk(word), hex(word))

    def test_lines(self):
        traps = trap_ends.wanted([2], "f", self.code)
        plain, = trap_ends.lines(traps, "f", [], False)
        self.assertIn("CAN ARRIVE AT A TRAP: instruction 2 of f, brk #1000, at 0x1008, for exactly those calls for which the statement says `.leaves 0`", plain)
        self.assertIn("The result ends there, before the brk is carried out.", plain)
        for absent in ("come back", "`allowed`", "answer", "not described"):
            self.assertNotIn(absent, plain)
        full, = trap_ends.lines(traps, "f", [0], True, ["g"], ["g"])
        for present in ("This is so if the assumed functions come back.", "Of calls that `allowed` leaves out nothing is said", "can hang on what the assumed functions answer", "is not described."):
            self.assertIn(present, full)

    def test_last_line_and_code(self):
        for never, conditional, words in ((False, False, "can arrive at a trap, checked"), (False, True, "can arrive at a trap, conditional"), (True, False, "no covered call returns, checked"), (True, True, "no covered call returns, conditional")):
            out = trap_ends.code(never, conditional)
            self.assertEqual((int(out), out.words), (7, words))
            self.assertFalse(out.words.startswith(("checked", "conditional")), out.words)            # These begin the lines of codes 0 and 4.
        self.assertNotIn("TRAP\nNO", trap_ends.verdict(True))
        self.assertIn("NO COVERED CALL RETURNS", trap_ends.verdict(True))


if __name__ == "__main__":
    unittest.main()
