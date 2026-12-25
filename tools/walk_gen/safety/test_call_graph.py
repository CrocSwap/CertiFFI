# SPDX-License-Identifier: Apache-2.0
"""Resolve direct calls of small synthetic listings."""
import unittest

from ..encodings import decode
from .call_graph import Call, calls, check, loaded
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
        with self.assertRaisesRegex(Gap, "recursive call leaf → leaf. Recursion is not covered: a function that "
                                         "calls itself, directly or through others, is refused"):
            check({"leaf": edge("leaf", "leaf")})
        with self.assertRaisesRegex(Gap, "recursive call leaf → mid → top → leaf"):
            check({"leaf": edge("leaf", "mid"), "mid": edge("mid", "top"), "top": edge("top", "leaf")})


class LoadedTests(unittest.TestCase):
    """What a claim with calls says is loaded. `some_total` calls `total` (example/w2-O2.elf, DESIGN.md)."""
    CALLS = {"total": (), "some_total": (Call("some_total", 3, "bl", 0x1000110, "total"),)}
    CODE = {"total": (0x1000110, [0xB4000141] + [0xD503201F] * 10),
            "some_total": (0x1000140, [0xB40000E1, 0xA9BF7BFD, 0x910003FD, 0x97FFFFF1, 0x91000400, 0xA8C17BFD,
                                      RET, 0xD28000E0, RET])}

    def refused(self, reason, listed=("total",), **code):
        with self.assertRaisesRegex(ValueError, reason):
            loaded("some_total", list(listed), self.CALLS, {**self.CODE, **code})

    def test_some_total_and_total(self):
        loaded("some_total", ["total"], self.CALLS, self.CODE)
        loaded("total", [], self.CALLS, self.CODE)

    def test_callee_at_2_60(self):
        """`E.Safe.low` refuses such code, so `Called` would never hold and the claim would be empty."""
        self.refused("the code of total at 0x1000000000000000 does not lie aligned below 2\\^55",
                     total=(2**60, self.CODE["total"][1]))
        self.refused("the code of total .* does not lie aligned below 2\\^55", total=(2**55 - 8, [RET, RET, RET]))
        self.refused("the code of total .* does not lie aligned below 2\\^55", total=(0x1000112, [RET]))

    def test_second_code_at_the_callers_address(self):
        """Another first word at the address of `some_total`: `CodeDet` would make the claim empty."""
        self.refused("the code of total and of some_total overlap", total=(0x1000140, [0xD2800000, RET]))
        self.refused("the code of total and of some_total overlap", total=(0x1000100, [RET] * 17))  # ends inside some_total

    def test_callee_not_in_the_call_graph(self):
        for listed in (("total", "other"), ("other",), (), ("total", "total")):
            with self.subTest(listed=listed):
                self.refused("the call graph of the program file says total", listed, other=(0x1000200, [RET]))

    def test_code_not_compared(self):
        code = dict(self.CODE)
        del code["total"]
        with self.assertRaisesRegex(ValueError, "the code of total was not compared with the program file"):
            loaded("some_total", ["total"], self.CALLS, code)
        self.refused("the code of total was not compared with the program file", total="not compared")


if __name__ == "__main__":
    unittest.main()
