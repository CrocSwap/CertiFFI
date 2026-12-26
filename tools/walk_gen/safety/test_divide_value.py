# SPDX-License-Identifier: Apache-2.0
"""Division by a constant in the pass-one tactic.

DIVIDE_LEAN=file python3 -m unittest walk_gen.safety.test_divide_value writes value goals for
`lake env lean file`: the tactic closes each division and rejects it for the changed programs and models.
"""
import os
import re
import unittest

from . import divide_value, matrix, scalar_blocks
from .scalar import reduction
from .scalar_flow import cases
from .test_scalar_flow import RET, compare, rows, value
from .typed_spec import Interface

HEAD = "abbrev U := BitVec 64\nabbrev U32 := BitVec 32\nlayout Demo from image using AAPCS64\n"


def constant(sf, reg, number):
    first, *rest = [(k, number >> 16 * k & 0xffff) for k in range(4 if sf else 2)]
    return [("movz", sf, *first, reg), *(("movk", sf, k, part, reg) for k, part in rest if part)]


def shift(tag, sf, count, rn, rd):
    return (tag, sf, sf, count, 63 if sf else 31, rn, rd)


def u32(factor=0xcccccccd, count=35):
    return [*constant(0, 1, factor), ("umaddl", 1, 31, 0, 0), shift("ubfm", 1, count, 0, 0), RET]


def u64(factor=0xcccccccccccccccd, count=3):
    return [*constant(1, 1, factor), ("umulh", 1, 0, 0), shift("ubfm", 1, count, 0, 0), RET]


def i32(factor=0x66666667, count=34, sign=31):
    return [*constant(0, 1, factor), ("smaddl", 1, 31, 0, 1), shift("sbfm", 1, count, 1, 1),
            ("subShift", 0, 2, 0, sign, 1, 0), RET]


def rest(times=10):
    return [*constant(0, 1, 0xcccccccd), ("umaddl", 1, 31, 0, 1), shift("ubfm", 1, 35, 1, 1),
            *constant(0, 2, times), ("msub", 0, 2, 0, 1, 0), RET]


def i64(bias=7, count=3):
    return [compare(0, 0), ("addImm", 1, 1, 0, bias, 0), ("csel", 1, 0, 11, 1, 0), shift("sbfm", 1, count, 0, 0), RET]


# The program, the width, the right models, wrong models, and changes that make the program wrong.
DIVISIONS = {
    "u32": (u32, 32, ["a / 10#32", "BitVec.ofNat 32 (a.toNat / 10)", "if a < 10#32 then 0#32 else a / 10#32"],
            ["a / 11#32", "a.sdiv 10#32", "(a + 9#32) / 10#32", "(a + 5#32) / 10#32"],
            [dict(factor=0xcccccccc), dict(count=36)]),
    "u64": (u64, 64, ["a / 10#64"], ["a / 9#64", "a.sdiv 10#64", "(a.setWidth 32 / 10#32).setWidth 64"],
            [dict(factor=0xcccccccccccccccc), dict(count=2)]),
    "i32": (i32, 32, ["a.sdiv 10#32", "BitVec.ofInt 32 (a.toInt.tdiv 10)"],
            ["a / 10#32", "a.sdiv 11#32", "a.sdiv (-10#32)", "BitVec.ofInt 32 (a.toInt / 10)"],
            [dict(factor=0x66666666), dict(count=33), dict(sign=30)]),
    # This multiplier is only just exact: it relies on the sign of the smallest number.
    "third": (lambda **change: i32(**{"factor": 0x55555556, "count": 32, **change}), 32, ["a.sdiv 3#32"],
              ["a / 3#32", "a.sdiv 4#32"], [dict(factor=0x55555557)]),
    "rest": (rest, 32, ["a % 10#32"], ["a % 11#32", "a.srem 10#32"], [dict(times=11)]),
    "i64": (i64, 64, ["a.sdiv 8#64"], ["a / 8#64", "BitVec.ofInt 64 (a.toInt / 8)"], [dict(bias=8), dict(count=4)]),
}


def source(name, width, model):
    ty, result = ("U32", "U32 @ x0") if width == 32 else ("U", "x0")
    return (HEAD + f"def quotient (a : {ty}) : {ty} := {model}\ncertify Demo.{name} (a : {ty} @ x0) "
            f"returns {result} frame 0 keeps abi\n  models quotient")


def goal(name, width, code, model, accepted, label):
    abi = Interface(0, 0)
    shown = value(reduction(code, abi, scalar_blocks.program(code, abi.scalar_inputs))[1])
    text = source(name, width, model)
    tactic = matrix.author(text, "Test", 1, {name: cases(code)}, divided={name: divide_value.closing(code, cases(code))})[0].split("models quotient\n    by ")[1].strip()
    ty = "U32" if width == 32 else "U"
    call = f"Demo.{name}.scalarValue a"
    claim = f"BitVec.setWidth 32 ({call}) = quotient (BitVec.setWidth 32 a)" if width == 32 else f"{call} = quotient a"
    proof = (f"example (a : BitVec 64) : {claim} := by\n  {tactic}" if accepted else
             f"example (a : BitVec 64) : True := by\n  fail_if_success (have : {claim} := by ({tactic}))\n  trivial")
    return (f"namespace {label}\nnamespace Demo.{name}\n{shown}\nend Demo.{name}\n"
            f"def quotient (a : {ty}) : {ty} := {model}\n{proof}\nend {label}\n")


def goals():
    text = ["import CertiFFI.Card.Entry.CallSafety.LoopScalar", "import CertiFFI.Card.Entry.CallSafety.BranchValue",
            f"import {divide_value.LIBRARY}", "set_option linter.all false", "noncomputable section",
            "abbrev U := BitVec 64", "abbrev U32 := BitVec 32", ""]
    for name, (program, width, right, wrong, changes) in DIVISIONS.items():
        todo = [(program(), model, True) for model in right] + [(program(), model, False) for model in wrong]
        todo += [(program(**change), right[0], False) for change in changes]
        text += [goal(name, width, rows(*code), model, accepted, f"{name}{k}")
                 for k, (code, model, accepted) in enumerate(todo)]
    return "\n".join(text)


class DivideTests(unittest.TestCase):
    def test_an_equal_model_needs_no_simplifier(self):
        text = divide_value.tactic("Demo.f", "m", "a_rule", {}, "simp [m]")
        self.assertTrue(text.startswith("first | (unfold Demo.f.scalarValue m; with_reducible rfl) | "))
        text = divide_value.tactic("Demo.f", "m, helper", "a_rule", {}, "simp [m]")
        self.assertTrue(text.startswith("first | (unfold Demo.f.scalarValue m helper; with_reducible rfl) | "))

    def test_which_functions_get_the_steps(self):
        for name, (program, *_) in DIVISIONS.items():
            with self.subTest(name=name):
                self.assertTrue(divide_value.divides(rows(*program())))
        for ops in ([("addImm", 1, 0, 0, 1, 0), RET], [("madd", 1, 1, 31, 0, 0), RET], [shift("ubfm", 1, 3, 0, 0), RET],
                    [("sbfm", 1, 1, 0, 31, 0, 0), RET]):
            with self.subTest(ops=ops):
                self.assertFalse(divide_value.divides(rows(*ops)))

    def test_word_products_get_the_steps(self):
        # The regular steps leave the 32-bit product as an integer product.
        for sf in (0, 1):
            with self.subTest(sf=sf):
                self.assertEqual(divide_value.divides(rows(("madd", sf, 1, 2, 0, 0), RET)), not sf)

    def test_pass_two_file_leads_to_the_shown_goal(self):
        text = source("u32", 32, "a / 10#32")
        divided = {"u32": divide_value.CLOSE}
        proof = matrix.author(text, "Test", 1, {}, divided=divided)[0]
        file = matrix.pass_two(text, "Test", {}, "⊢ a = b", divided)
        steps = file.split("Keep them.\n")[1].split("\n  -- Prove")[0].strip().removeprefix("all_goals ")
        self.assertIn("DivideValue", steps)
        self.assertNotIn("first |", steps)
        # The same steps as in pass 1, but what is known about the full register stays available.
        self.assertEqual(steps.count("low_a : "), 1)
        self.assertTrue(proof.rstrip().endswith("| " + steps.replace("low_a : ", "")))
        self.assertNotIn("DivideValue", matrix.pass_two(text, "Test", {}, "⊢ a = b"))

    def test_hidden_definitions_keep_the_full_rfl(self):
        text = source("u32", 32, "a / 10#32")
        for start, reducible in (("", True), ("section\n", False)):
            with self.subTest(start=start):
                proof = matrix.author(text.replace("def ", start + "def ", 1), "Test", 1, {}, divided={"u32": divide_value.CLOSE})[0]
                regular = proof[proof.index(divide_value.CLOSE) + len(divide_value.CLOSE):]
                self.assertEqual("| rfl" not in regular, reducible)

    def test_products_of_variables_skip_omega(self):
        for name, (program, *_) in DIVISIONS.items():
            with self.subTest(name=name):
                self.assertFalse(divide_value.multiplies(rows(*program())))
        for op, products in ((("madd", 0, 1, 2, 0, 0), True), (("madd", 0, 9, 2, 0, 0), False), (("msub", 1, 1, 2, 0, 0), True)):
            with self.subTest(op=op):
                self.assertEqual(divide_value.multiplies(rows(("movz", 0, 0, 10, 9), op, RET)), products)
        text = source("u32", 32, "a / 10#32")
        varied, plain = rows(("madd", 0, 1, 2, 0, 0), RET), rows(("madd", 1, 1, 2, 31, 0), RET)
        for code, count, expected in ((varied, 1, divide_value.ORDER), (varied, 33, divide_value.QUICK),
                                      (plain, 32, divide_value.CLOSE), (plain, 33, divide_value.QUICK)):
            with self.subTest(count=count, expected=expected[:20]):
                close = divide_value.closing(code, count)
                self.assertEqual(close, expected)
                self.assertIn(close, matrix.author(text, "Test", 1, {}, divided={"u32": close})[0])
        # omega searches for minutes if it sees products of variables or nested shifts.
        self.assertNotIn("omega", divide_value.QUICK)
        before, after = divide_value.ORDER.split("omega")
        self.assertTrue(before.endswith(f"({divide_value.NAMED}; (repeat' split) <;> bv_"))
        self.assertEqual(after, ")")
        for refused in ("(_ * _ : BitVec _)", "(_ : BitVec _) >>> (_ : Nat)"):
            self.assertIn(f"(fail_if_success conv in {refused} => skip)", divide_value.NAMED)

    def test_tactic(self):
        text = source("u32", 32, "a / 10#32")
        for blocks in ({}, {"u32": 1}):
            with self.subTest(blocks=blocks):
                regular = matrix.author(text, "Test", 1, blocks)[0]
                divided = matrix.author(text, "Test", 1, blocks, divided={"u32": divide_value.CLOSE})[0]
                self.assertNotIn("DivideValue.", regular)
                _, first, *_, last = divided.split(" | (unfold Demo.u32.scalarValue; (try unfold")
                self.assertIn("DivideValue.unsigned", first)
                # The last alternative always succeeds and leaves the division for the author.
                self.assertIn("DivideValue.foldRemainder", last)
                self.assertNotIn("bv_omega", last)
                self.assertTrue(divided.startswith(regular[:regular.index("    by all_goals")]))
                self.assertEqual(regular, matrix.author(text, "Test", 1, blocks, divided={"other": divide_value.CLOSE})[0])
        self.assertNotIn("DivideValue.", matrix.author(text + " by rfl", "Test", 2, divided={"u32": divide_value.CLOSE})[0])

    def test_large_numbers_are_not_unfolded(self):
        divided = matrix.author(source("u32", 32, "a / 10#32"), "Test", 1, {"u32": 1}, divided={"u32": divide_value.CLOSE})[0]
        self.assertIsNone(re.search(r"[|(] rfl\b|first \| rfl\b", divided))

    def test_goals(self):
        text = goals()
        self.assertEqual((text.count("example"), text.count("\n  fail_if_success (have : ")),
                         (sum(len(r) + len(w) + len(c) for _, _, r, w, c in DIVISIONS.values()),
                          sum(len(w) + len(c) for _, _, _, w, c in DIVISIONS.values())))
        if path := os.environ.get("DIVIDE_LEAN"):
            with open(path, "w", encoding="utf-8") as stream:
                stream.write(text)


if __name__ == "__main__":
    unittest.main()
