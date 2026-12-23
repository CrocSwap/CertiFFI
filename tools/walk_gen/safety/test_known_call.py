# SPDX-License-Identifier: Apache-2.0
"""Generate tail calls from small synthetic images, and refuse the unsupported ones."""
import unittest
from unittest.mock import patch

from . import certification, known_call
from .call_graph import calls, check
from .compose import Gap
from .linked import _function

ADD1, RET = 0x91000400, 0xD65F03C0
TRIPLE = 0x8B000400            # add x0, x0, x0, lsl #1
SWAP = 0xAA0103E0              # mov x0, x1
CMP, CSEL = 0xEB01001F, 0x9A802020
CBZ, NOP = 0xB4000040, 0xD503201F
HEAD = "layout Demo from image using AAPCS64\n"


def cert(name, args="(x : U @ x0)", result="x0", model="f"):
    return f"certify Demo.{name} {args} returns {result} frame 0 keeps abi\n  models {model}\n"


def b(word, start, target, link=False):
    return (0x94000000 if link else 0x14000000) | ((target - start) // 4 - word) & (1 << 26) - 1


class KnownCallTests(unittest.TestCase):
    def generate(self, listings, text, **options):
        """`listings` maps a name to (address, words)."""
        pcs = {name: pc for name, (pc, _) in listings.items()}
        entries = {pc: {name} for name, pc in pcs.items()}

        def load(_, names):
            from ..encodings import decode
            from .compose import ENCODINGS
            names, graph = tuple(names), {}
            for name in names:
                pc, words = listings[name]
                rows = [decode(name, i, w, ENCODINGS) for i, w in enumerate(words)]
                graph[name] = calls(name, rows, pc, {n: pcs[n] for n in names}, entries)
            check(graph)
            return {n: _function(n, pcs[n], tuple(listings[n][1]), graph[n]) for n in names}
        with patch.object(certification.linked, "load_image", load):
            return certification.generate(None, HEAD + text, "Test", **options)

    BUMP = {"bump": (0x1000, (ADD1, RET))}
    TAIL = {**BUMP, "thrice": (0x1010, (TRIPLE, b(1, 0x1010, 0x1000)))}
    NESTED = {**TAIL, "again": (0x1020, (SWAP, b(1, 0x1020, 0x1010)))}
    PAIR = "(x : U @ x0) (y : U @ x1)"

    def test_shared_and_nested(self):
        listings = {**self.NESTED, "other": (0x1030, (ADD1, b(1, 0x1030, 0x1000)))}
        out = self.generate(listings, cert("bump") + cert("thrice") + cert("again", self.PAIR) + cert("other"),
                            author_module="Test.Author")
        image = out["Image"]
        # The certificate is found by name. No other fact about the call reaches the author.
        self.assertEqual(image.count(":= by exact _root_.Demo.bump.certified)"), 2)
        self.assertEqual(image.count(":= by exact _root_.Demo.thrice.certified)"), 1)
        self.assertIn("child (v0)", image)
        # The author's file elaborates this default, so the name must be complete.
        self.assertIn(":= by exact _root_.Test.Demo.thrice.inImage)", image)
        self.assertIn("import " + known_call.LIBRARY, image)
        # Exact step counts and the code of all reached functions.
        self.assertIn("abbrev steps : Nat := 2 + (2 + (2))", image)
        again = image[image.index("namespace Test.Demo.again"):image.index("end Test.Demo.again")]
        for name in ("bump", "thrice"):
            self.assertIn(f"_root_.Test.Demo.{name}.Loaded img plan E", again)
        self.assertNotIn("Demo.other", again)
        self.assertEqual(out["Witnesses"].count("theorem loadedHere : Linked image jointPlan machine"), 3)
        self.assertEqual(out["Witnesses"].count("theorem loadedHere : Loaded image accessPlan machine"), 1)

    def test_branching_callee(self):
        listings = {"pick": (0x1000, (CBZ, ADD1, RET)), "top": (0x1010, (TRIPLE, b(1, 0x1010, 0x1000)))}
        image = self.generate(listings, cert("pick") + cert("top"))["Image"]
        self.assertIn("def arg0 (x : BitVec 64) : BitVec 64", image)
        self.assertIn("abbrev steps (s : State) : Nat := 2 + (if _root_.Test.Demo.pick.branchTaken "
                      "(arg0 s.regs.gpr[0]) then 2 else 3)", image)

    def test_narrow_words(self):
        narrow = cert("bump", "(x : U32 @ x0)", "U32 @ x0")
        image = self.generate(self.TAIL, narrow + cert("thrice", "(x : U32 @ x0)", "U32 @ x0"))["Image"]
        self.assertIn("def scalarValue (child : BitVec 32 → BitVec 32) (x : BitVec 64) : BitVec 32", image)
        self.assertIn("child ((v0).extractLsb' 0 32)", image)
        with self.assertRaisesRegex(Gap, "bump defines only the low 32 bits of x0. Declare returns U32"):
            self.generate(self.TAIL, narrow + cert("thrice"))

    def test_symbol_names_do_not_capture(self):
        listings = {"img": self.TAIL["bump"], "s": self.TAIL["thrice"]}
        image = self.generate(listings, cert("img") + cert("s"))["Image"]
        self.assertIn("{child : BitVec 64 → BitVec 64}", image)

    def test_refused(self):
        leaf = cert("bump")
        for name, words, args, result, reason in (
                ("continues", (b(0, 0x1010, 0x1000, link=True), RET), "(x : U @ x0)", "x0",
                 "in top: calls bump and continues afterwards. BL overwrites X30"),
                ("other result", (b(0, 0x1010, 0x1000),), "(x : U @ x0)", "x1",
                 "bump returns in x0, but this function declares x1"),
                ("missing argument", (b(0, 0x1010, 0x1000),), "(x : U @ x3)", "x0",
                 "bump reads x0, which is neither an argument nor computed here"),
                ("two exits", (CBZ, b(1, 0x1010, 0x1000), RET), "(x : U @ x0)", "x0",
                 "must be the only exit of a straight-line function"),
                ("inside the callee", (b(0, 0x1010, 0x1004),), "(x : U @ x0)", "x0",
                 "0x1004 is not the entry of a function")):
            with self.subTest(name), self.assertRaisesRegex(Gap, reason) as caught:
                self.generate({**self.BUMP, "top": (0x1010, words)}, leaf + cert("top", args, result))
            self.assertIn("top", str(caught.exception))
        for reg in (18, 19, 29, 30):  # movz xN, #1
            with self.subTest(preserved=reg), self.assertRaisesRegex(Gap, "in top: write to platform, callee-save"):
                self.generate({**self.BUMP, "top": (0x1010, (0xD2800020 | reg, b(1, 0x1010, 0x1000)))},
                              leaf + cert("top"))
        kept = self.generate({**self.BUMP, "top": (0x1010, (0xD2800020 | 17, b(1, 0x1010, 0x1000)))},
                             leaf + cert("top"))["Image"]
        self.assertIn("18 ≤ j → g[j] = s.regs.gpr[j]", kept)
        with self.assertRaisesRegex(Gap, "calls bump, which has no certify line"):
            self.generate(self.TAIL, cert("thrice"))
        with self.assertRaisesRegex(Gap, "calls bump, which is certified later"):
            self.generate(self.TAIL, cert("thrice") + leaf)
        loop = {"a": (0x1000, (b(0, 0x1000, 0x1010),)), "b": (0x1010, (b(0, 0x1010, 0x1000),))}
        with self.assertRaisesRegex(Gap, "recursive call a → b → a"):
            self.generate(loop, cert("a") + cert("b"))


if __name__ == "__main__":
    unittest.main()
