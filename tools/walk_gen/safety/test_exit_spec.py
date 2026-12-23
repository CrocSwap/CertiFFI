# SPDX-License-Identifier: Apache-2.0
"""Headers of searches, their default proof and their concrete examples."""
from types import SimpleNamespace
import unittest

from .exit_spec import interfaces, matches
from .exit_witnesses import emit
from .matrix import author, summary
from .test_exit_fold import countdown, find, plan, search

HEAD = "layout Demo from image using AAPCS64\ncertify Demo.f "
TAIL = " returns U32 @ x0 frame 0 keeps abi\n  models g"
PAIR = "(a : roArray U8 @ x0 length x2) (b : roArray U8 @ x1 length x2)"


def read(args, tail=TAIL):
    return interfaces(HEAD + args + tail)[1]["f"]


class HeaderTests(unittest.TestCase):
    def test_roles(self):
        s = read(PAIR)
        self.assertEqual([(a.name, a.width, a.reg) for a in s.arrays], [("a", 1, 0), ("b", 1, 1)])
        self.assertEqual((s.bound, s.end, s.result, s.result_bits), (2, False, 0, 32))
        s = read("(a : roArray (BitVec 32) @ x0 endAt x1) (b : roArray U32 @ x2 sameLength a) (k : U8 @ x3)")
        self.assertTrue(s.end and s.same)
        self.assertEqual(s.scalars[0].bits, 8)
        self.assertEqual(s.lean_abi, "⟨[.array 0 (.endAt 1), .array 2 (.sameLength 0), .scalar 3], .value 0, 0⟩")
        self.assertEqual(read(PAIR, TAIL.replace("U32 @ x0", "x0")).result_bits, 64)
        self.assertEqual(read(PAIR, TAIL.replace("U32", "I32")).result_bits, 32)

    def test_pointer_result(self):
        for tail, shape, model in [("ptr b @ x0", ".pointer 1 0", "Nat"),
                                   ("ptr a @ x0 or null", ".pointerOrNull 0 0", "Option Nat")]:
            s = read(PAIR, TAIL.replace("U32 @ x0", tail))
            self.assertIn(shape, s.lean_abi)
            self.assertTrue(s.domain.endswith(" → " + model))
        with self.assertRaisesRegex(ValueError, "after ptr"):
            read(PAIR, TAIL.replace("U32 @ x0", "ptr c @ x0"))

    def test_other_forms_are_untouched(self):
        self.assertFalse(matches(HEAD + "(x : U @ x0)" + TAIL))
        self.assertFalse(matches(HEAD + "(xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                                 "  loop xs.prefix p => g p\n  models g"))

    def test_refused_headers(self):
        for args, tail in [
                (PAIR.replace("length x2) (b", "length x3) (b"), TAIL),
                (PAIR.replace("length x2) (b", "endAt x2) (b"), TAIL),
                (PAIR.replace("@ x1 length x2", "@ x1 sameLength c"), TAIL),
                (PAIR.replace("@ x1", "@ x0"), TAIL),
                (PAIR.replace("b :", "a :"), TAIL),
                (PAIR.replace("@ x0 length x2", "@ x0 sameLength b"), TAIL),
                (PAIR + " (c : roArray U8 @ x3 length x2)", TAIL),
                (PAIR + " (k : U8 @ x9)", TAIL),
                (PAIR + " (k : Nat @ x3)", TAIL),
                (PAIR, TAIL.replace("U32", "U8")),
                (PAIR, TAIL.replace("frame 0", "frame 16"))]:
            with self.subTest(args=args, tail=tail), self.assertRaises(ValueError):
                read(args, tail)

    def test_default_proof(self):
        source, layout, name, array = author(HEAD + PAIR + TAIL, "Test", 1)
        self.assertEqual((layout, name, array), ("Demo", "f", True))
        self.assertIn("(induction a generalizing b with", source)
        source = author(HEAD + PAIR + TAIL + " by\n  exact proof", "Test", 2)[0]
        self.assertTrue(source.endswith("exact proof"))

    def test_summary(self):
        text = summary(dict(status="pass", stage="complete", abi="search", layout="Demo", symbol="f"))
        self.assertIn("empty input, an early exit and a full scan", text)
        self.assertIn("one or two readable arrays", text)

    def test_examples(self):
        fn = SimpleNamespace(name="f", pc=0x210120, words=(0,) * 10, rows=(0,) * 10, widths=(1,) * 10)
        text = emit(fn, plan(countdown(), search()), "T", "Demo", author_namespace="T.Author")
        # The second of three pairs differs, so one of three visits is left out.
        self.assertIn("steps [7, 7, 7] [7, 0, 7] = 13", text)
        self.assertIn("steps [] [] = 4", text)
        self.assertIn("steps [7, 7] [7, 7] = 16", text)
        for name in ("empty", "early", "full"):
            self.assertIn(f"namespace {name}Case", text)
        self.assertEqual(text.count("concrete_run _root_.T.Author.Demo.f.certified"), 3)
        abi = search(((1, 0),), 1, ((8, 2),), bits=64)
        text = emit(fn, plan(find(), abi), "T", "Demo")
        self.assertIn(f"setIfInBounds 2 {(1 << 63) + 128}", text)
        self.assertIn("steps [7, 128, 7] 128", text)
