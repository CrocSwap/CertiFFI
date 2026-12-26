# SPDX-License-Identifier: Apache-2.0
"""The words of a pass about the number of instructions."""
import unittest

from . import matrix, step_limit

ARRAY = "certifyDemo.equal(a:roArrayU32@x0endAtx1)(b:roArrayU32@x2sameLengtha)returnsU32@x0frame0keepsabi"
SCALAR = "certifyDemo.bump(x:U@x0)returnsx0frame0keepsabi"
TAKEN = "certifyDemo.find(n:roArrayU32@x0lengthx1)(m:U32@x2)returnsx0frame0keepsabi"
LOOP = "certifyDemo.bits(n:U@x0)returnsx0frame0keepsabi"


def said(*pairs, **more):
    return step_limit.lines({"accepted": {"interface": [line for line, _ in pairs], "limits": [
        dict(symbol=line[12:line.index("(")], **x) for line, x in pairs]}, **more})


class StepLimitTests(unittest.TestCase):
    def test_formula(self):
        self.assertIn(": at most 5 + 7 * n until the call returns, where n is the number of elements of `a`. The return instruction is counted. ",
                      said((ARRAY, dict(constant=5, each=7))))
        self.assertIn(": at most 2 until the call returns. ", said((SCALAR, dict(constant=2, each=0))))

    def test_another_letter(self):
        self.assertIn("5 + 7 * k until the call returns, where k is the number of elements of `n`", said((TAKEN, dict(constant=5, each=7))))

    def test_what_it_is_not(self):
        """The sentence stands with every limit, and matrix.TIME follows it in the pass."""
        for pairs in ([(SCALAR, dict(constant=2, each=0))], [(SCALAR, dict(constant=2, each=0)), (LOOP, dict(why="decreases"))]):
            self.assertTrue(said(*pairs).endswith(step_limit.NOT + "\n"))
        for word in ("without interruption", "CONDITIONS below", "can be higher", "no limit on time or cycles"):
            self.assertIn(word, step_limit.NOT)

    def test_none(self):
        text = said((LOOP, dict(why="decreases")))
        self.assertIn("none shown. For a proof by hand, and for a loop with a `decreases` line, the tool has no useful limit yet.", text)
        self.assertNotIn("at most", text)
        self.assertIn("a gap in the tool, not a fault", said((SCALAR, dict(why="no limit is known"))))

    def test_a_proof_by_hand(self):
        """It has the same reason, also without a loop. So the line must not say that there is a loop or a `decreases` line."""
        text = matrix.summary(dict(status="pass", stage="complete", abi="hand", by_hand=True, symbols=["bump"], accepted=dict(
            certificates=[dict(theorem="Demo.bump.certified", model="bump")], claims=["bump: NumberLoop"], interface=[SCALAR],
            limits=[dict(symbol="bump", why="decreases")])))
        self.assertIn(f"{step_limit.HEAD}: none shown. For a proof by hand, ", text)
        self.assertNotIn("The loop has", text)

    def test_calls(self):
        text = said((SCALAR, dict(constant=9, each=0)), calls=True)
        self.assertIn("The return instruction is counted, and so are the instructions of the functions that are called.", text)

    def test_every_function(self):
        text = said((ARRAY, dict(constant=5, each=7)), (SCALAR, dict(constant=2, each=0)))
        self.assertIn("\n- `equal`: at most 5 + 7 * n", text)
        self.assertIn("\n- `bump`: at most 2 until the call returns.\n", text)
        with self.assertRaises(ValueError):
            step_limit.lines({"accepted": {"interface": [ARRAY, SCALAR], "limits": [dict(symbol="equal", constant=5, each=7)]}})

    def test_the_right_function(self):
        with self.assertRaises(ValueError):
            step_limit.lines({"accepted": {"interface": [ARRAY], "limits": [dict(symbol="bump", constant=2, each=0)]}})

    def test_an_array_is_needed(self):
        """A limit for each element without an array would name nothing."""
        with self.assertRaises(ValueError):
            said((SCALAR, dict(constant=5, each=7)))

    def test_place_in_the_pass(self):
        report = dict(status="pass", stage="complete", abi="array", symbols=["equal"], accepted=dict(
            certificates=[dict(theorem="Demo.equal.certified", model="equal")], claims=["equal: Array"], interface=[ARRAY],
            limits=[dict(symbol="equal", constant=5, each=7)]))
        text = matrix.summary(report)
        self.assertIn(step_limit.lines(report) + matrix.TIME, text)


if __name__ == "__main__":
    unittest.main()
