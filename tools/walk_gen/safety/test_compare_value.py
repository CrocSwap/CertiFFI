# SPDX-License-Identifier: Apache-2.0
"""Conditions read from NZCV are stated over the operands of the comparison.

Set COMPARE_LEAN to a file name to write every equation used here as a Lean file.
"""
import os
import unittest

from ..compose_cases import listing
from . import compare_value as cv, flag_value, scalar
from .compose import ENCODINGS, Gap, compose
from .typed_spec import Interface

VALUES = {1: "a", 2: "b", 3: "c", 4: "d"}


def row(*op):
    return listing(op, encodings=ENCODINGS)[0]


def producers(sf):
    """Every family with a value form, at one width."""
    yield from (("subsImm", sf, 31, 1, 7, 0), ("subsImm", sf, 5, 1, 7, 1), ("addsImm", sf, 31, 1, 7, 0),
                ("addsImm", sf, 31, 1, 0, 0), ("addsImm", sf, 5, 1, 7, 1), ("andsImm", sf, 0, 0, 3, 1, 31))
    for kind in range(3):
        yield from ((tag, sf, kind, 2, 3, 1, 31) for tag in ("subsShift", "addsShift"))
    yield from (("andsShift", sf, 3, 2, 3, 1, 31), ("andsShift", sf, 0, 1, 0, 1, 31),
                ("subsShift", sf, 0, 1, 0, 31, 31), ("subsShift", sf, 0, 2, 0, 1, 31))
    for option in range(8):
        yield from (("subsExtend", sf, 2, option, shift, 1, 31) for shift in (0, 2, 4))


def selects(sf, cond):
    for tag in cv.SELECTS:
        yield from ((tag, sf, rm, cond, rn, 0) for rm, rn in ((4, 3), (3, 3), (31, 3), (3, 31), (31, 31)))


def simulate(kind, a, b, w):
    """NZCV by definition, for the conditions below."""
    full = (a & b) if kind == "and" else a + (b if kind == "add" else (1 << w) - b)
    r = full % (1 << w)

    def signed(x):
        return x - (1 << w) if x >> (w - 1) else x
    exact = signed(a) + signed(b) if kind == "add" else signed(a) - signed(b)
    logical = kind == "and"
    return (r >> (w - 1)) << 3 | (r == 0) << 2 | (not logical and full >> w) << 1 | (
        not logical and signed(r) != exact)


def evaluate(prop, a, b, w):
    """Read a proposition as Python. Unsigned order and the wrapped sum are those of BitVec."""
    class Bits(int):
        def __add__(self, y): return Bits((int(self) + int(y)) % (1 << w))
        def __sub__(self, y): return Bits((int(self) - int(y)) % (1 << w))
        def __and__(self, y): return Bits(int(self) & int(y))
        @property
        def toInt(self): return int(self) - (1 << w) if self >> (w - 1) else int(self)

    def overflow(v):
        return not -(1 << (w - 1)) <= v < 1 << (w - 1)
    text = prop
    for old, new in ((" = true", ""), ("BitVec.saddOverflow a b", "over(a.toInt + b.toInt)"),
                     ("BitVec.ssubOverflow a b", "over(a.toInt - b.toInt)"), ("&&&", "&"), (" = ", " == "),
                     ("≤", "<="), ("≠", "!="), ("∧", "and"), ("∨", "or"), ("¬", "not ")):
        text = text.replace(old, new)
    return bool(eval(text, {"a": Bits(a), "b": Bits(b), "over": overflow}))


class CompareValueTests(unittest.TestCase):
    def test_statements_agree_with_flags(self):
        w = 64
        edge = (0, 1, 2, 5, (1 << 63) - 1, 1 << 63, (1 << 63) + 1, (1 << 64) - 5, (1 << 64) - 1)
        for kind, op in (("sub", ("subsShift", 1, 0, 2, 0, 1, 31)), ("add", ("addsShift", 1, 0, 2, 0, 1, 31)),
                         ("and", ("andsShift", 1, 0, 2, 0, 1, 31))):
            flags = cv.producer(0, row(*op), VALUES)
            for cond in range(16):
                prop, _ = flags.condition(cond)
                for a in edge:
                    for b in edge:
                        self.assertEqual(evaluate(prop, a, b, w), cv.holds(cond, simulate(kind, a, b, w)),
                                         (kind, cond, prop, a, b))

    def test_no_machine_flags_in_a_value(self):
        for sf in (0, 1):
            for op in producers(sf):
                flags = cv.producer(0, row(*op), VALUES)
                for cond in range(16):
                    for use in selects(sf, cond):
                        expr = cv.use(1, row(*use), VALUES, flags).expr
                        for name in ("condHolds", "FlagValue", "regValue", "#4", "AddWithCarry"):
                            self.assertNotIn(name, expr)

    def test_negative_constant(self):
        flags = cv.producer(0, row("addsImm", 1, 31, 1, 5, 0), VALUES)
        self.assertEqual(flags.condition(11)[0], "a.toInt < (18446744073709551611#64).toInt")
        self.assertIn("CompareValue.negate", flags.condition(0)[1])
        # Zero has no negation with the same carry. A kept sum stays a sum.
        self.assertEqual(cv.producer(0, row("addsImm", 1, 31, 1, 0, 0), VALUES).condition(2)[0], "a + 0#64 < a")
        self.assertEqual(cv.producer(0, row("addsImm", 1, 4, 1, 5, 0), VALUES).condition(2)[0], "a + 5#64 < a")

    def test_conditional_comparison(self):
        first = cv.producer(0, row("subsShift", 1, 0, 2, 0, 1, 31), VALUES)
        inside = cv.producer(1, row("ccmpReg", 1, 3, 9, 1, 2), VALUES, first)
        self.assertEqual(inside.condition(9)[0], "(a ≤ b) ∧ (a ≤ c)")
        self.assertEqual(inside.condition(8)[0], "(b < a) ∨ (c < a)")
        again = cv.producer(2, row("ccmpImm", 0, 4, 1, 3, 0), VALUES, inside)
        self.assertEqual(again.condition(0)[0],
                         "((b < a) ∨ (a ≠ c)) ∧ ((BitVec.setWidth 32 c) = 4#32)")

    def test_refusals(self):
        first = cv.producer(0, row("subsShift", 1, 0, 2, 0, 1, 31), VALUES)
        carry = cv.producer(1, row("sbcs", 1, 4, 3, 31), VALUES, first)
        self.assertEqual(carry.condition(3)[0], "c.toNat < d.toNat + (if a < b then 1 else 0)")
        for cond in (6, 7, 8, 9, 12, 13):
            with self.assertRaisesRegex(Gap, "no value form of condition"):
                carry.condition(cond)
        always = cv.producer(1, row("ccmpReg", 1, 3, 14, 1, 2), VALUES, first)
        with self.assertRaisesRegex(Gap, "under condition AL"):
            always.condition(0)
        with self.assertRaisesRegex(Gap, "no value form of the flags"):
            cv.producer(0, row("addImm", 1, 0, 1, 1, 0), VALUES)
        with self.assertRaisesRegex(Gap, "no value form of this use"):
            cv.use(1, row("addImm", 1, 0, 1, 1, 0), VALUES, first)

    def test_compared_values_survive_an_overwrite(self):
        # CMP X0, X1; MOVZ X0; MOVZ X1; CSEL X0, X0, X1, LO
        rows = listing(("subsShift", 1, 0, 1, 0, 0, 31), ("movz", 1, 0, 3, 0), ("movz", 1, 0, 4, 1),
                       ("csel", 1, 1, 3, 0, 0), ("ret", 30), encodings=ENCODINGS)
        abi = Interface(0, 0, extra_inputs=(1,))
        model = scalar.emit(rows, abi, compose(rows, inputs=abi.scalar_inputs)).split("theorem prove")[0]
        self.assertIn("if x0 < x1 then v1 else v2", model)
        self.assertIn("scalarValue (x0 x1 ", model)

    def test_conditional_comparison_keeps_registers(self):
        rows = listing(("subsShift", 1, 0, 0, 0, 1, 31), ("ccmpReg", 1, 2, 9, 0, 2),
                       ("csinc", 1, 31, 8, 31, 0), ("ret", 30), encodings=ENCODINGS)
        abi = Interface(0, 0, extra_inputs=(1, 2))
        text = scalar.emit(rows, abi, compose(rows, inputs=abi.scalar_inputs))
        self.assertIn("if (x1 ≤ x0) ∧ (x0 ≤ x2) then 1#64 else 0#64", text.split("theorem prove")[0])
        self.assertIn("have write1 : (path0.after1 img (initial s)).g = (path0.after0 img (initial s)).g := rfl", text)

    def test_zero_branches(self):
        # CBZ X0 to the second return, or an increment before the first.
        for tag, sf, prop in (("cbz", 1, "x = 0#64"), ("cbnz", 1, "x ≠ 0#64"),
                              ("cbz", 0, "(BitVec.setWidth 32 x) = 0#32")):
            rows = listing((tag, sf, 3, 0), ("addImm", 1, 0, 0, 1, 0), ("ret", 30), ("ret", 30),
                           encodings=ENCODINGS)
            cost, proof = scalar.reduction(rows, Interface(0, 0), compose(rows, inputs={0: "x"}))
            self.assertIn(f"decide ({prop})", cost.prelude)
            self.assertIn(f"CompareValue.{tag}{'X' if sf else 'W'}", proof)
        rows = listing(("cbz", 1, 3, 31), ("addImm", 1, 0, 0, 1, 0), ("ret", 30), ("ret", 30),
                       encodings=ENCODINGS)
        with self.assertRaises(ValueError):
            scalar.reduction(rows, Interface(0, 0), compose(rows, inputs={0: "x"}))

    @unittest.skipUnless(os.environ.get("COMPARE_LEAN"), "no output file")
    def test_write_equations(self):
        with open(os.environ["COMPARE_LEAN"], "w") as file:
            file.write(equations())


def equations():
    """One Lean example per producer, and one per condition and use."""
    lines = ["import CertiFFI.Card.Entry.CallSafety.LoopScalar",
             "open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Entry.CallSafety",
             "open CertiFFI.Card.Rules.Release.Export IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms",
             "variable (g : Vector (BitVec 64) 31) (pc sp : BitVec 64) (fl : BitVec 4)"]
    raw = {r: f"g[{r}]" for r in range(31)}

    def used(flags, term, ops):
        term = f"({term})"
        for op in ops:
            r = row(*op)
            use = cv.use(1, r, raw, flags)
            expr, rule = flag_value.operation(1, r, "g", raw, flags=term, sp="sp", pc="pc")
            lines.append(f"example : {expr} = {use.expr} :=\n  have h : condHolds {use.cond}#4 {term} = "
                         f"decide ({use.prop}) := {use.proof}\n  {use.rule.format(test='h')}")
    for sf in (0, 1):
        for op in producers(sf):
            r = row(*op)
            term, rule = flag_value.nzcv(0, r, "g", raw, flags=None, sp="sp", pc="pc")
            lines.append(f"example := {rule}")
            flags = cv.producer(0, r, raw)
            sample = op[0] != "subsExtend" or op[4] == 0
            for cond in range(16):
                all_uses = list(selects(sf, cond))
                full = op == ("subsShift", sf, 0, 2, 0, 1, 31)
                used(flags, term, all_uses if full else all_uses[:1] if sample else ())
        for tag, rhs in (("ccmpReg", 3), ("ccmpImm", 9), ("ccmnImm", 9), ("ccmnImm", 0)):
            for nzcv in (0, 2, 4, 9):
                first = row("subsShift", 1, 0, 2, 0, 1, 31)
                before = cv.producer(0, first, raw)
                start = flag_value.nzcv(0, first, "g", raw, flags=None)[0]
                r = row(tag, sf, rhs, 9, 4, nzcv)
                term, rule = flag_value.nzcv(1, r, "g", raw, flags=f"({start})", sp="sp", pc="pc")
                lines.append(f"example := {rule}")
                chain = cv.producer(1, r, raw, before)
                for cond in range(16):
                    used(chain, term, list(selects(sf, cond))[:1])
        for add, tag in (("addsShift", "adcs"), ("subsShift", "sbcs")):
            first = row(add, 1, 0, 2, 0, 1, 31)
            before = cv.producer(0, first, raw)
            start = f"({flag_value.nzcv(0, first, 'g', raw, flags=None)[0]})"
            used(before, start, [(tag, sf, 4, 3, 0)])
            r = row(tag, sf, 4, 3, 31)
            chain = cv.producer(1, r, raw, before)
            for cond in (0, 1, 2, 3, 4, 5, 10, 11, 14):
                prop, proof = chain.condition(cond)
                pair = "adc" if add == "addsShift" else "sbc"
                need, ready = before.condition(2 if pair == "adc" else 3)
                expr, _ = flag_value.nzcv(1, r, "g", raw, flags=start)
                lines.append(f"example : condHolds {cond}#4 {expr} = decide ({prop}) := by\n"
                             f"  rw [CompareValue.{pair}{'X' if sf else 'W'} g[3] g[4] ({ready})]\n  exact {proof}")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    unittest.main()
