# SPDX-License-Identifier: Apache-2.0
"""Resolve direct calls of small synthetic listings."""
import unittest

from ..encodings import decode
from .call_graph import Call, calls, check
from .compose import ENCODINGS, Gap

RET, ADD1 = 0xD65F03C0, 0x91000400


def bl(delta):
    return 0x94000000 | delta & (1 << 26) - 1


def b(delta):
    return 0x14000000 | delta & (1 << 26) - 1


class CallGraphTests(unittest.TestCase):
    ENTRY = {"leaf": 0x1000, "mid": 0x1100, "top": 0x1200}
    SYMBOLS = {0x1000: {"leaf"}, 0x1100: {"mid"}, 0x1200: {"top"}, 0x1300: {"other", "alias"}}

    def of(self, name, *words, declared=None):
        rows = [decode(name, i, w, ENCODINGS) for i, w in enumerate(words)]
        return calls(name, rows, self.ENTRY[name], declared or self.ENTRY, self.SYMBOLS)

    def to(self, name, word, target):
        return (target - self.ENTRY[name] - 4 * word) // 4

    def test_resolved(self):
        there = bl(self.to("mid", 1, 0x1000)), b(self.to("mid", 2, 0x1000))
        self.assertEqual(self.of("mid", ADD1, *there),
                         (Call("mid", 1, "bl", 0x1000, "leaf"), Call("mid", 2, "jump", 0x1000, "leaf")))
        self.assertEqual([c.tail for c in self.of("mid", ADD1, *there)], [False, True])
        # Branches inside the listing are not calls.
        self.assertEqual(self.of("leaf", b(1), 0xB4000040, ADD1, RET), ())

    def test_unknown_targets(self):
        for words, reason in (
                ((bl(self.to("top", 0, 0x1300)), RET), "calls alias or other, which has no certify line"),
                ((bl(self.to("top", 0, 0x1004)), RET), "0x1004 is not the entry"),
                ((b(self.to("top", 0, 0x1000) + 1),), "0x1004 is not the entry"),
                ((0xB4000000 | 0x40 << 5, RET), "conditional branch to 0x1300 outside")):
            with self.subTest(reason), self.assertRaisesRegex(Gap, reason) as caught:
                self.of("top", *words)
            self.assertIn("in top", str(caught.exception))
            self.assertEqual(caught.exception.word, 0)
        # A certified callee would return past the end of the caller.
        with self.assertRaisesRegex(Gap, "in top: a call is the last instruction") as caught:
            self.of("top", RET, bl(self.to("top", 1, 0x1000)))
        self.assertEqual(caught.exception.word, 1)
        # Without its certify line a known function is refused by name.
        with self.assertRaisesRegex(Gap, "calls leaf, which has no certify line"):
            self.of("top", bl(self.to("top", 0, 0x1000)), RET, declared={"top": 0x1200})

    def test_order(self):
        def edge(a, c):
            return (Call(a, 3, "bl", self.ENTRY[c], c),)
        check({"leaf": (), "mid": edge("mid", "leaf"), "top": edge("top", "mid") + edge("top", "leaf")})
        with self.assertRaisesRegex(Gap, "in mid: calls leaf, which is certified later"):
            check({"mid": edge("mid", "leaf"), "leaf": ()})
        with self.assertRaisesRegex(Gap, "recursive call leaf → leaf"):
            check({"leaf": edge("leaf", "leaf")})
        with self.assertRaisesRegex(Gap, "recursive call leaf → mid → top → leaf"):
            check({"leaf": edge("leaf", "mid"), "mid": edge("mid", "top"), "top": edge("top", "leaf")})


if __name__ == "__main__":
    unittest.main()
