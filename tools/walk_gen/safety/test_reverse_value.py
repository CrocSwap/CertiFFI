# SPDX-License-Identifier: Apache-2.0
"""Byte reversal of the stored element, and reversals that must be refused."""
import unittest
from types import SimpleNamespace
from unittest.mock import patch

from ..compose_cases import listing
from ..encodings import decode
from . import array_fold, certification, linked, matrix, scalar
from .compose import ENCODINGS, Gap, compose
from .map_fold import result_term
from .map_spec import Map, Operand
from .test_map_fold import WALK, plan, shape, source
from .typed_spec import Interface


def loop(*ops, wide=0, n=1, x=8):
    """Clang: a post-indexed cursor and a falling count around the given instructions."""
    k = len(ops)
    return [("cbz", 1, 5 + k, n), ("ldrU", wide, 0, 0, x), ("subsImm", 1, n, n, 1, 0), *ops,
            ("strPost", wide, 8 if wide else 4, 0, x), ("condBranch", -3 - k, 1), ("ret", 30)]


W, X = ("rev", 0, 0, 8, 8), ("rev", 1, 1, 8, 8)
LONG = shape("rw", 64, bound=1)


class ReversalTests(unittest.TestCase):
    def test_values(self):
        for ops, abi, term in (
                (loop(W), WALK, "StoreLoop.reverse32 e0"),
                (loop(X, wide=1), LONG, "StoreLoop.reverse64 e0"),
                (loop(W, W), WALK, "StoreLoop.reverse32 (StoreLoop.reverse32 e0)"),
                (loop(W, ("orn", 0, 0, 8, 0, 31, 8)), WALK, "~~~(StoreLoop.reverse32 e0)"),
                (loop(("addImm", 0, 8, 8, 7, 0), W), WALK, "StoreLoop.reverse32 (e0 + 7#32)"),
                # The upper half of X8 is zero after REV W8.
                (loop(W, wide=1), LONG, "BitVec.setWidth 64 (StoreLoop.reverse32 (BitVec.setWidth 32 e0))"),
                # REV X8 moves the four low bytes to the top, so the store sees the zero-extended half only.
                (loop(X), WALK, "BitVec.setWidth 32 (StoreLoop.reverse64 (BitVec.setWidth 64 e0))")):
            with self.subTest(term):
                self.assertEqual(result_term(plan(ops, abi), ""), f"l0.map (fun e0 => {term})")

    def test_three_arrays(self):
        """The names e3 and e6 are also inside `reverse32` and `reverse64`."""
        ops = [("cbz", 1, 13, 3), ("ldrU", 0, 0, 1, 8), ("ldrU", 0, 0, 2, 9), ("ldrU", 0, 0, 0, 10),
               ("addImm", 1, 1, 1, 4, 0), ("addImm", 1, 2, 2, 4, 0), ("subsImm", 1, 3, 3, 1, 0), W,
               ("eorShift", 0, 0, 9, 0, 8, 8), ("eorShift", 0, 0, 10, 0, 8, 8), ("eorShift", 0, 0, 4, 0, 8, 8),
               ("strPost", 0, 4, 0, 8), ("condBranch", -11, 1), ("ret", 30)]
        for a, b, k in ((2, 3, 1), (1, 3, 2), (1, 2, 3)):
            args = sorted((source(a, 32, 1), source(b, 32, 2), Operand(k, "scalar", 32, 4)), key=lambda x: x.index)
            with self.subTest(scalar=k):
                self.assertEqual(result_term(plan(ops, shape("rw", 32, *args, bound=3)), ""),
                                 f"List.zipWith (fun e0 p => (((StoreLoop.reverse32 p.1) ^^^ p.2) ^^^ e0) ^^^ v{k}) "
                                 f"l0 (l{a}.zip l{b})")
        abi = Map((Operand(0, "rw", 64, 0), source(1, 64, 1), source(6, 64, 2)), 3, False, False)
        made = SimpleNamespace(interface=abi, result="(StoreLoop.reverse64 e6) ^^^ e1", used={1, 6})
        self.assertEqual(result_term(made, ""), "List.zipWith (fun e0 p => (StoreLoop.reverse64 p.2) ^^^ p.1) l0 (l1.zip l6)")

    def test_not_an_element(self):
        for reg in (0, 1):
            with self.subTest(reg), self.assertRaisesRegex(Gap, "cannot show that the stored value is computed only from"):
                plan(loop(("rev", 1, 1, reg, 8), wide=1), LONG)

    def test_import(self):
        """Only a program with a reversal needs the library module."""
        header = ("layout Demo from image using AAPCS64\ncertify Demo.f (d : rwArray U32 @ x0 length x1) returns void "
                  "frame 0 keeps abi models f\n")
        for ops, wanted in ((loop(W), True), (loop(("orn", 0, 0, 8, 0, 31, 8)), False)):
            rows = tuple(listing(*ops))
            fn = linked._function("f", 0x80001000, tuple(row.word for row in rows), ())
            with self.subTest(wanted), patch.object(linked, "load_image", return_value={"f": fn}):
                image = certification.generate(None, header, "Check")["Image"]
                self.assertEqual("CertiFFI.Card.Entry.CallSafety.ReverseValue\n" in image, wanted)
                self.assertEqual("StoreLoop.Low.rev32" in image, wanted)

    def test_import_without_a_loop(self):
        """Pass 1 reads REV as joined bytes with two lemmas of this module (ntohl). `try` hides it if they are missing."""
        for reg, load in (("x : U32 @ x0", []), ("t : roTable U32 @ x0 fixed 1", [("ldrU", 0, 0, 0, 0)])):
            header = (f"layout Demo from image using AAPCS64\ncertify Demo.f ({reg}) returns U32 @ x0 frame 0 keeps abi "
                      "models f\n")
            for op, wanted in (("rev", 0, 0, 0, 0), True), (("orn", 0, 0, 0, 0, 31, 0), False):
                rows = tuple(listing(*load, op, ("ret", 30)))
                fn = linked._function("f", 0x80001000, tuple(row.word for row in rows), ())
                with self.subTest(reg, wanted=wanted), patch.object(linked, "load_image", return_value={"f": fn}):
                    image = certification.generate(None, header, "Check")["Image"]
                    self.assertEqual(f"{certification.REVERSE}\n" in image, wanted)
                    self.assertEqual("Scalar.reverseValue" in image, wanted)
        self.assertIn("Low.rev32", matrix._packed(["f"]))
        self.assertIn("Low.rev64", matrix._packed(["f"]))

    def test_other_reversals(self):
        # REV32 on X8, and a word that no instruction has. Only one bit differs from REV or REV16.
        for word in (0xDAC00908, 0x5AC00D08):
            with self.subTest(hex(word)), self.assertRaises(ValueError):
                decode("test", 0, word, ENCODINGS)
        for word, row in ((0x5AC00508, ("rev16", (0, 8, 8))), (0xDAC00508, ("rev16", (1, 8, 8))),
                          (0x5AC00908, ("rev", (0, 0, 8, 8))), (0xDAC00D08, ("rev", (1, 1, 8, 8)))):
            found = decode("test", 0, word, ENCODINGS)
            self.assertEqual((found.tag, found.fields), row)

    def test_repeated_half_words(self):
        """Straight code names each step, so its text grows by the same amount. A loop has one term, and refuses the second."""
        size = []
        for n in range(1, 6):
            rows = listing(*[("rev16", 1, 0, 0)] * n, ("ret", 30))
            size.append(len(scalar.emit(rows, Interface(0, 0), compose(rows, inputs={0: "x"}))))
        self.assertEqual(len({b - a for a, b in zip(size, size[1:])}), 1)

        def total(*ops):
            rows = listing(("cbz", 1, len(ops) + 8, 1), ("movz", 1, 0, 0, 7), ("ldrPost", 1, 8, 0, 4), *ops,
                           ("addShift", 1, 0, 4, 0, 7, 7), ("subsImm", 1, 1, 1, 1, 0), ("condBranch", -3 - len(ops), 1),
                           ("orr", 1, 0, 7, 0, 31, 0), ("ret", 30), ("movz", 1, 0, 0, 0), ("ret", 30))
            return array_fold.analyze(compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1), Interface(0, 0, 1))
        swap = ("rev16", 1, 4, 4)
        total(swap)
        for ops in ((swap, swap), (swap, ("addImm", 1, 4, 4, 1, 0), swap), (swap,) * 4):
            with self.subTest(ops), self.assertRaisesRegex(Gap, "a second REV16 on the same value"):
                total(*ops)

    def test_half_words_in_an_array(self):
        for sf, abi in ((0, WALK), (1, LONG)):
            with self.subTest(sf), self.assertRaisesRegex(Gap, "REV16 is not supported in a loop over an array"):
                plan(loop(("rev16", sf, 8, 8), wide=sf), abi)


if __name__ == "__main__":
    unittest.main()
