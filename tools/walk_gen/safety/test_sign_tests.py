# SPDX-License-Identifier: Apache-2.0
"""Rows 52 and 71 (D4063): every spelling of the sign test that we know, with what the search does with it."""

from itertools import product
import re
import unittest

from . import matrix, sign_tests

HEAD = "def f (x y : U32) : Bool := "
# (spelling, less, a, b): the note says that it is not the same as "a is (not) less than b".
FOUND = [
    ("(x - y).toInt < 0", True, "x", "y"),
    ("0 > (x - y).toInt", True, "x", "y"),
    ("(x - y).toInt > 0", True, "y", "x"),
    ("0 < (x - y).toInt", True, "y", "x"),
    ("(x - y).toInt ≤ 0", False, "y", "x"),
    ("(x - y).toInt <= 0", False, "y", "x"),
    ("0 ≥ (x - y).toInt", False, "y", "x"),
    ("0 >= (x - y).toInt", False, "y", "x"),
    ("0 ≤ (x - y).toInt", False, "x", "y"),
    ("(x - y).toInt ≥ 0", False, "x", "y"),
    ("(x - y).toInt >= 0", False, "x", "y"),
    ("(x - y).toInt ≥ 1", True, "y", "x"),
    ("(x - y).toInt > -1", False, "x", "y"),
    ("-1 < (x - y).toInt", False, "x", "y"),
    ("(x - y).toInt ≤ -1", True, "x", "y"),
    ("(x - y).toInt < 1", False, "y", "x"),
    ("1 ≤ (x - y).toInt", True, "y", "x"),
    ("(x - y).slt 0", True, "x", "y"),
    ("(x - y).sle 0", False, "y", "x"),
    ("(x - y).slt 0#32", True, "x", "y"),
    ("(x - y).sle (0 : U32)", False, "y", "x"),
    ("(0#32).slt (x - y)", True, "y", "x"),
    ("(0 : U32).sle (x - y)", False, "x", "y"),
    ("0#32.slt (x - y)", True, "y", "x"),
    ("BitVec.slt (x - y) 0", True, "x", "y"),
    ("BitVec.sle (x - y) 0#32", False, "y", "x"),
    ("BitVec.slt 0 (x - y)", True, "y", "x"),
    ("BitVec.sle 0#32 (x - y)", False, "x", "y"),
    ("!(x - y).slt 0", True, "x", "y"),
    ("!((x - y).sle 0)", False, "y", "x"),
    ("¬ (x - y).toInt < 0", True, "x", "y"),
    ("¬((x - y).toInt > 0)", True, "y", "x"),
    ("decide ((x - y).toInt > 0)", True, "y", "x"),
    ("not ((x - y).slt 0)", True, "x", "y"),
    ("(x - y).msb", True, "x", "y"),
    ("!(x - y).msb", True, "x", "y"),
    ("(x - y).msb = false", True, "x", "y"),
    ("BitVec.msb (x - y)", True, "x", "y"),
    ("(y - x).toInt < 0", True, "y", "x"),
    ("(y - x).toInt > 0", True, "x", "y"),
    ("(x - y).toInt\n    < 0", True, "x", "y"),
    ("(x - y : U32).toInt < 0", True, "x", "y"),
    ("((x - y)).toInt < 0", True, "x", "y"),
    ("((x - y).toInt) < 0", True, "x", "y"),
    ("(x - y).toInt < (0 : Int)", True, "x", "y"),
    ("(x-y).toInt<0", True, "x", "y"),
    ("(x - y).toInt > 0 ∧ x = 3", True, "y", "x"),
    ("x = 3 ∧ (x - y).toInt > 0", True, "y", "x"),
    ("if (x - y).toInt > 0 then true else false", True, "y", "x"),
    ("if h : (x - y).toInt > 0 then true else false", True, "y", "x"),
    ("let d := x - y; d.toInt < 0", True, "x", "y"),
    ("let d := x - y\n  d.toInt > 0", True, "y", "x"),
    ("let d : U32 := x - y\n  0 < d.toInt", True, "y", "x"),
    ("let d := (x - y).toInt; d < 0", True, "x", "y"),
    ("let d := (x - y).toInt\n  if 0 < d then true else false", True, "y", "x"),
    ("let d := x - y; d.slt 0", True, "x", "y"),
    ("let d := x - y; !d.msb", True, "x", "y"),
    ("let d := x - y; BitVec.slt d 0", True, "x", "y"),
    ("have d := x - y; d.sle 0", False, "y", "x"),
    ("(x - y) >>> 31 = 1", True, "x", "y"),
    ("let d := x - y; d >>> 31 = 1#32", True, "x", "y"),
    ("(BitVec.sub x y).toInt < 0", True, "x", "y"),
    ("(x * 2 - y).toInt < 0", True, "x * 2", "y"),
    ("(x + 1 - y).toInt < 0", True, "x + 1", "y"),
    ("(x - y <<< 1).toInt < 0", True, "x", "y <<< 1"),
    ("(g x - y).toInt < 0", True, "g x", "y"),
    ("(x - y).toInt < 0x0", True, "x", "y"),
    ("true && (x - y).slt 0", True, "x", "y"),
    ("(x - y).toInt < 01", False, "y", "x"),
    ("xs.any (fun v => (x - y).toInt < 0)", True, "x", "y"),
    ("(fun v => (x - y).toInt < 0) 1", True, "x", "y"),
    ("(fun v ↦ (x - y).toInt < 0) 1", True, "x", "y"),
    ("match x with | 0 => (x - y).toInt < 0 | _ => true", True, "x", "y"),
    ("match x with\n  | 0 =>\n    (x - y).toInt < 0\n  | _ => true", True, "x", "y"),
    ("bif (x - y).toInt < 0 then true else false", True, "x", "y"),
    ("(⟨(x - y).toInt < 0, 1⟩ : Bool × Nat).1", True, "x", "y"),
    ("true ^^ (x - y).toInt < 0", True, "x", "y"),
    ("show Bool from (x - y).toInt < 0", True, "x", "y"),
    ("let q := [x]\n  0 > (x - y).toInt", True, "x", "y"),
    ("let q := (x)\n  0 ≤ (x - y).toInt", False, "x", "y"),
    ("let d := x - y; (d.toInt) < 0", True, "x", "y"),
    ("let d := x - y; (d).slt 0", True, "x", "y"),
    ("let d := x - y; 0 < (d.toInt)", True, "y", "x"),
    ("x = 3 /\\ (x - y).toInt < 0", True, "x", "y"),
    ("(x - y).toInt < 0 /\\ x = 3", True, "x", "y"),
    ("x = 3 \\/ (x - y).toInt < 0", True, "x", "y"),
    ("0 > (x - y).toInt \\/ x = 3", True, "x", "y"),
    ("x = 3 -> (x - y).toInt < 0", True, "x", "y"),
    ("(x - y).toInt < 0 ^^ true", True, "x", "y"),
    ("0 > (x - y).toInt ^^ true", True, "x", "y"),
    ("id $ (x - y).toInt < 0", True, "x", "y"),
    ("\n  let a :=\n    x + 1\n  (x - y).toInt < 0", True, "x", "y"),
    ("\n  let a := match x with\n    | 0 => y\n    | _ => x\n  (x - y).toInt < 0", True, "x", "y"),
    ("\n  let d :=\n    x - y\n  d.toInt < 0", True, "x", "y"),
    ("x + (x - y) >>> 31 = 1", True, "x", "y"),
    ("let d := x - y\n    * x\n  d.msb", True, "x", "y * x"),
]
# No test of the sign of one difference: a note would be wrong here.
OTHER = [
    "x.toInt < y.toInt",
    "0 < (x - y).toInt / 2",
    "\n  let d := x - y\n    + x\n  d.toInt < 0",
    "g (x - y) >>> 31 = 1",
    "~~~(x - y) >>> 31 = 1",
    "(x - y).slt 1_000",
    "x * (x - y).toInt < 0",
    "x.toInt - (x - y).toInt < 0",
    "f x (x - y).toInt > 0",
    "(x - y) >>> 31 >>> 1 = 1",
    "let d := x - y\n    &&& x\n  d.msb",
    "let d := (x - y).toInt\n    + 5\n  d < 0",
    "x.toInt ^ (x - y).toInt < 0",
    "x.toInt / (x - y).toInt < 0",
    "0 < (x - y).toInt - 5",
    "5 + (x - y).toInt > 0",
    "(x - y).toInt < 5",
    "(x - y).toNat < 0",
    "(x + y).toInt < 0",
    "(x - y + 1).toInt < 0",
    "x.toInt - y.toInt < 0",
    "(x.toInt - y.toInt) < 0",
    "x.toInt * (x - y).toInt < 0",
    "-(x - y).toInt < 0",
    "(x &&& y - 1).toInt < 0",
    "(-x).toInt < 0",
    "let d := x - y; let d := x; d.toInt < 0",
    "let d := x - y; (fun d => d.toInt < 0) x",
    "(x - y).toInt < 0 + 5",
    "(x - y) >>> 30 = 1",
    "(x - y).toInt = 0",
    "(x - y).slt 5",
    "x - y < 0",
    "(x - y).toInt.toNat < 0",
    "let d := x + y; d.toInt < 0",
]
# Tests of the sign that this text search does not find. If one of them is found one day, move it up.
NOT_FOUND = [
    "(x + -y).toInt < 0",
    "(x.sub y).toInt < 0",
    "(x - y) ≥ 0x80000000#32",
    "(x - y).toNat ≥ 2 ^ 31",
    "(x - y).getLsbD 31",
    "(x - y) &&& 0x80000000#32 ≠ 0",
    "(x - y |>.toInt) < 0",
    "neg (x - y)",
    "(fun d => d.toInt < 0) (x - y)",
    "match x - y with | d => d.toInt < 0",
    "(x - y).toInt.sign = -1",
    "max 0 (x - y).toInt = 0",
    "(x - y).sshiftRight 31 = 0",
    "let (d, e) := (x - y, x); d.toInt < 0",
    "(x - y).toInt + 1 ≤ 0",
    "(x - y).toInt < y.toInt - y.toInt",
]

# The search of d69d08e5, for test_nothing_lost.
_O = r"([\w'.#]+)"
_D = rf"\(\s*{_O}\s*-\s*{_O}\s*\)"
OLD = re.compile(rf"{_D}\.toInt\s*<\s*0\b|\b0\s*>\s*{_D}\.toInt|{_D}\.slt\s+0\b|"
                 rf"\b0\s*(?:≤|<=)\s*{_D}\.toInt|{_D}\.toInt\s*(?:≥|>=)\s*0\b")
# What may stand before and after a sign test.
PREFIXES = [
    "calc ", "by exact ", "show Bool by exact ", "~", "g x ", "k ⊕ ", "cond (", "{", "#[", "λ v, ",
    "", "A /\\ ", "A \\/ ", "A -> ", "A → ", "A ∧ ", "A ∨ ", "A ↔ ", "A <-> ", "A && ", "A || ", "A ^^ ", "A ≠ ",
    "A != ", "A == ", "A = ", "A <;> ", "! ", "¬ ", "not ", "decide (", "(", "g x $ ", "g x <| ", "if ", "if h : ",
    "bif ", "unless ", "while ", "suffices ", "show Bool from ", "fun a => ", "fun a ↦ ", "xs.any (fun a => ",
    "xs.all fun a => ", "· ", "⟨", "⟨1, ", "[", "{ v := ", "@id (", "do return ", "match x with | 0 => ",
    "match x with\n  | 0 => ", "let a := x; ", "let a := x\n  ",
    "let a := match x with\n    | 0 => y\n    | _ => x\n  ", "let a : U :=\n    x + y\n  ", "let a := (x)\n  ",
    "let a := [x]\n  ", "let a := ⟨x⟩\n  ", "have h : 1 = 1 := by\n    decide\n  ", "have h : 1 = 1 := rfl; ",
    "let q := x -- c\n  ", "where\n  ", "else\n    ", "if A then\n    ", "A ∧\n    ", "A &&\n    ", "A\n    && ",
    "-- c\n  ", "id (α := Bool) <| ", "∃ a, ", "∀ a, ", "A ∈ ", "if let some a := z then ", "if A then b else ",
    "return ", "x = y ∧ ¬ ",
]
SUFFIXES = [
    "", " /\\ A", " \\/ A", " -> A", " ∧ A", " ∨ A", " && A", " || A", " ^^ A", " ↔ A", " = A", " == A", " ≠ A",
    " then 1 else 0", "\n  then 1 else 0", ")", ") xs", "⟩", "]", " }", ", 1⟩", " | _ => 1", "; x", " := 3", " -- c",
    " ∧\n A", " do", " |> not",
]


class SignTests(unittest.TestCase):
    def test_found(self):
        for body, less, a, b in FOUND:
            place, = sign_tests.tests(HEAD + body)
            self.assertEqual((place["less"], place["a"], place["b"]), (less, a, b), body)
            self.assertEqual(len(matrix.sign_notes(HEAD + body)), 1, body)

    def test_others(self):
        for body in OTHER + NOT_FOUND:
            self.assertEqual(sign_tests.tests(HEAD + body), [], body)

    def test_nothing_lost(self):
        """D4064: where the search of d69d08e5 found a sign test, this one finds it, too."""
        spellings = ("(x - y).toInt < 0", "0 > (x - y).toInt", "0 ≤ (x - y).toInt", "(x - y).toInt >= 0", "(x - y).slt 0")
        count = 0
        for before, test, after in product(PREFIXES, spellings, SUFFIXES):
            text = matrix.typed_spec._headers(HEAD + before + test + after)
            if any(OLD.search(line) for line in text.split("\n")):
                count += 1
                self.assertTrue(sign_tests.tests(text), (before, test, after))
        self.assertGreater(count, 9000)

    def test_kept(self):
        """After a function name main has the note, too, though the test is about more there. It stays (D4064)."""
        for body in ("g (x - y).toInt < 0",):
            self.assertTrue(OLD.search(body) and sign_tests.tests(HEAD + body), body)

    def test_meaning(self):
        """On all pairs of 4-bit numbers: where the difference fits, the test is the comparison that the note names;
        for the smallest number and 1, the example of the note, it is not."""
        run = {"<": int.__lt__, "≤": int.__le__, ">": int.__gt__, "≥": int.__ge__}
        count = 0
        for order, holds in run.items():
            for bound in (-1, 0, 1):
                if (meaning := sign_tests._meaning(order, bound, "x", "y")) is None:
                    continue
                count += 1
                less, a, b = meaning
                for x in range(-8, 8):
                    for y in range(-8, 8):
                        value = {"x": x, "y": y}
                        meant = (value[a] < value[b]) == less
                        wrapped = (x - y + 8) % 16 - 8
                        if wrapped == x - y:
                            self.assertEqual(holds(wrapped, bound), meant, (order, bound, x, y))
                        if (value[a], value[b]) == (-8, 1):
                            self.assertNotEqual(holds(wrapped, bound), meant, (order, bound))
        self.assertEqual(count, 8)

    def test_one_note_for_a_place(self):
        """R1 9188: `x - 100` inside a sign test gets no second note as an argument minus a written number."""
        for body in ("(x - 100).toInt < 0", "(x - 100).toInt > 0", "(x - 100).toInt ≤ 0", "(x - 100).sle 0",
                     "0 < (x - 100).toInt", "(x - 100).msb", "BitVec.slt (x - 100) 0"):
            text = "-- a\n" + HEAD + body + "\n"
            self.assertEqual(len(matrix.sign_notes(text)), 1, body)
            self.assertEqual(matrix.own_lines(text), [], body)
        self.assertEqual(len(matrix.own_lines(HEAD + "(x - 100).toInt < 5\n")), 1)
        # R1 1cd2: with a name the difference may also be used as a number. Both notes.
        text = HEAD + "let d := x - 100; if d.toInt < 0 then d else 0\n"
        self.assertEqual((len(matrix.sign_notes(text)), len(matrix.own_lines(text))), (1, 1))

    def test_place(self):
        text = ("/- (x - y).toInt < 0 -/\n@[simp] def g (x y : U8) : Bool :=\n  let d := x - y\n  -- a line\n"
                "  !(d.toInt > 0)\ntheorem t (x y : U8) : (x - y).toInt < 0 := sorry\n")
        place, = sign_tests.tests(matrix.typed_spec._headers(text))
        self.assertEqual((place["model"], place["line"], place["text"]), ("g", 5, "d.toInt > 0"))
        # A name of the arguments that is bound again may have another type: no example.
        self.assertNotIn("for x =", matrix.sign_notes(HEAD + "let x := y; (x - y).toInt < 0")[0])


if __name__ == "__main__":
    unittest.main()
