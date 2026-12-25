# SPDX-License-Identifier: Apache-2.0
"""Headers of searches, their default proof and their concrete examples."""
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from . import certification

from .exit_spec import interfaces, matches
from .exit_value import Test
from .exit_witnesses import Bits, _evaluator, emit
from .matrix import author, check_reading, declared_shape, form, interfaces_for, summary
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

    def test_pointer_dispatch(self):
        for suffix in ("", " or null"):
            text = HEAD + PAIR + TAIL.replace("U32 @ x0", "ptr a @ x0" + suffix)
            self.assertEqual(form(text), "search")
            with patch.object(certification, "_generate_search") as search:
                certification.generate(None, text, "Test")
                search.assert_called_once()

    def test_other_forms_are_untouched(self):
        self.assertFalse(matches(HEAD + "(x : U @ x0)" + TAIL))
        self.assertFalse(matches(HEAD + "(xs : roArray U @ x0 length x1) returns x0 frame 0 keeps abi\n"
                                 "  loop xs.prefix p => g p\n  models g"))

    def test_acceptance_states_the_header(self):
        for args, tail, items, result in [
                (PAIR, TAIL, [["ExitArg.array", 0, ["ExitBound.length", 2]],
                              ["ExitArg.array", 1, ["ExitBound.length", 2]]], ["ExitResult.value", 0]),
                ("(a : roArray U32 @ x0 endAt x1) (b : roArray U32 @ x2 sameLength a) (k : U8 @ x3)",
                 TAIL.replace("U32 @ x0", "ptr b @ x0 or null"),
                 [["ExitArg.array", 0, ["ExitBound.endAt", 1]], ["ExitArg.array", 2, ["ExitBound.sameLength", 0]],
                  ["ExitArg.scalar", 3]], ["ExitResult.pointerOrNull", 1, 0])]:
            text = HEAD + args + tail
            abi = interfaces_for(text, form(text))[1]["f"]
            self.assertEqual(declared_shape(abi), ["ExitShape.mk", ["list", "ExitArg", *items], result, 0])
            reading = {"layout": "layoutDemofromimageusingAAPCS64",
                       "certify": ["".join(("certify Demo.f " + args + tail).split()).split("models")[0]],
                       "models": ["g"]}
            check_reading(text, reading)
            with self.assertRaisesRegex(ValueError, "different certify line"):
                check_reading(text, {**reading, "certify": [reading["certify"][0].replace("x1", "x4")]})

    def test_neighbouring_forms(self):
        word = "(xs : roArray U32 @ x0 length x1) (k : U32 @ x2) returns x0 frame 0 keeps abi"
        self.assertEqual(form(HEAD + word + " models g"), "search")
        # The same tokens after a record layout select the record fold.
        self.assertEqual(form("layout Demo from image using AAPCS64 record Row stride 4 [k : U32 @ 0]\n"
                              "certify Demo.f " + word.replace("U32 @ x0", "Row @ x0") + " models g"), "record")
        self.assertIsNone(form(HEAD + word + " loop xs.prefix p => g p k models g"))
        values = HEAD + word + " loop (lo hi) invariant (True) decreases (hi - lo) models g"
        self.assertEqual(form(values), "values")
        self.assertFalse(matches(values))
        self.assertEqual(interfaces_for(values, form(values))[1]["f"].values, ("lo", "hi"))
        with self.assertRaisesRegex(ValueError, "no loop clause for a search"):
            author(HEAD + word.replace("U32", "U") + " loop p models g", "Test", 1)
        with self.assertRaisesRegex(ValueError, "search that may stop early takes one or two arrays"):
            author(HEAD + PAIR + " returns U8 @ y0 frame 0 keeps abi models g", "Test", 1)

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
        self.assertEqual((layout, name, array), ("Demo", ("f",), True))
        self.assertIn("(induction a generalizing b with", source)
        source = author(HEAD + PAIR + TAIL + " by\n  exact proof", "Test", 2)[0]
        self.assertTrue(source.endswith("exact proof"))

    def test_summary(self):
        text = summary(dict(status="pass", stage="complete", abi="search", layout="Demo", symbol="f",
                            accepted={"certificates": [{"theorem": "Demo.f.certified", "model": "g"}], "claims": ["f: Search"]}))
        # message-4 names no witness inputs; the form's conditions are a bullet of CONDITIONS.
        self.assertNotIn("Lean also checked", text)
        self.assertIn("\n- Every declared array must be readable over its full length, even past", text)

    def test_examples(self):
        fn = SimpleNamespace(name="f", pc=4096, words=(0,) * 10, rows=(0,) * 10, widths=(1,) * 10)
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

    def test_examples_with_a_conditional_select(self):
        # Compare two texts and ignore upper case in the first one, as a header name in HTTP.
        ops = [("cbz", 1, 11, 2), ("ldrbPost", 1, 0, 8), ("ldrbPost", 1, 1, 9),
               ("subImm", 0, 10, 8, 65, 0), ("addImm", 0, 11, 8, 32, 0), ("subsImm", 0, 31, 10, 26, 0),
               ("csel", 0, 8, 3, 11, 8), ("subsShift", 0, 0, 9, 0, 8, 31), ("condBranch", 5, 1),
               ("subsImm", 1, 2, 2, 1, 0), ("condBranch", -9, 1),
               ("movz", 0, 1, 0, 0), ("ret", 30), ("movz", 0, 0, 0, 0), ("ret", 30)]
        fn = SimpleNamespace(name="f", pc=4096, words=(0,) * 15, rows=(0,) * 15, widths=(1,) * 15)
        found = plan(ops, search())
        self.assertIn("if decide", found.hit.left + found.hit.right)
        self.assertIn("namespace earlyCase", emit(fn, found, "T", "Demo"))
        hit = _evaluator(found)
        for a in range(256):
            for b in (a, a ^ 32, 0):
                lower = a + 32 if 65 <= a <= 90 else a
                self.assertEqual(hit({"x": Bits(a, 8), "y": Bits(b, 8)}), lower != b)

    def test_exit_test_language(self):
        def value(text, x, y=0, k=0):
            hit = Test("ne", f"(if {text} then 1#8 else 0#8)", "0#8")
            run = _evaluator(SimpleNamespace(hit=hit, search=SimpleNamespace(scalars=(8,))))
            return run({"x": Bits(x, 8), "y": Bits(y, 8), "k0": Bits(k, 8)})
        for x in (0, 1, 127, 128, 255):
            for y in (0, 1, 127, 128, 255):
                sx, sy = (v - 256 * (v > 127) for v in (x, y))
                for text, want in [
                        ("decide (x < y)", x < y), ("decide (x ≤ (key0 s))", x <= y),
                        ("(x == y)", x == y), ("(x != y)", x != y),
                        ("(BitVec.slt x y)", sx < sy), ("(BitVec.sle x y)", sx <= sy),
                        ("(BitVec.slt (BitVec.signExtend 32 x) (BitVec.signExtend 32 y))", sx < sy),
                        ("(BitVec.getLsbD x 7)", x > 127), ("(!BitVec.getLsbD (x ^^^ y) 0)", (x ^ y) % 2 == 0),
                        ("decide ((if (x == y) then 3#8 else x) < 4#8)", x == y or x < 4),
                        ("decide ((if (x == 0#8) then (if (y == 0#8) then 1#8 else 2#8) else "
                         "(if (y == 1#8) then 3#8 else 4#8)) < 3#8)", x == 0),
                        ("decide ((if (x == 0#8) then 9#8 else (if (y == 1#8) then 3#8 else 4#8)) < 4#8)",
                         x != 0 and y == 1)]:
                    with self.subTest(text=text, x=x, y=y):
                        self.assertEqual(value(text, x, y, y), want)
        for text in ("(foo x)", "decide (x < 1#16)", "(BitVec.ult x y)", "condHolds 3#4 x"):
            with self.subTest(text=text), self.assertRaises(ValueError):
                value(text, 1)
