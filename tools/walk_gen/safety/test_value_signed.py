# SPDX-License-Identifier: Apache-2.0
"""Signed decisions of a value loop keep their machine meaning."""
from types import SimpleNamespace
import unittest

from ..compose_cases import listing as code
from . import (certification, value_bounds, value_goals, value_link, value_loop, value_segment,
               value_spec, value_trace, value_visit)
from .compose import Gap
from .test_loop_paths import ret


def scan(exit_code=10, wide=1, swap=False):
    """for (i = 3; i < n; i++) if (xs[i] == 0) break; with a signed bound test."""
    compare = ("subsShift", wide, 0, 3, 0, 1, 31) if swap else ("subsShift", wide, 0, 1, 0, 3, 31)
    return code(("movz", 1, 0, 0, 3), compare,
                ("condBranch", 5, exit_code), ("ldrReg", 1, 3, 3, 1, 0, 4),
                ("cbz", 1, 3, 4), ("addImm", 1, 3, 3, 1, 0),
                ("jump", -5), ret)


def select(code_, unsigned=False):
    """Count elements below a 32-bit key with CSINC on a signed or unsigned test."""
    return code(("movz", 1, 0, 0, 3), ("movz", 1, 0, 0, 5),
                ("subsShift", 1, 0, 1, 0, 3, 31), ("condBranch", 6, 2),
                ("ldrReg", 0, 3, 3, 1, 0, 4), ("subsShift", 0, 0, 2, 0, 4, 31),
                ("csinc", 1, 5, code_, 5, 5), ("addImm", 1, 3, 3, 1, 0), ("jump", -6),
                ("orr", 1, 0, 5, 0, 31, 0), ret)


ARRAY = value_loop.ValueInterface((("xs", 64, 0, 1),), 3, ("i",), "True", "i")


def build(rows, abi=ARRAY):
    program = certification.plan(SimpleNamespace(rows=rows), abi)
    plan = value_trace.visits(program, abi)
    em = value_visit.Emitter(program, abi, plan)
    return program, plan, em


class SignedOrder(unittest.TestCase):
    def test_branch_polarity_and_operand_order(self):
        left, right = "(BitVec.ofNat 64 v0).toInt", "(BitVec.ofNat 64 a0.length).toInt"
        for exit_code, swap, test, taken in ((10, False, f"({left} < {right})", False),
                                             (13, True, f"({left} < {right})", False),
                                             (12, False, f"({right} < {left})", True),
                                             (11, True, f"({right} < {left})", True)):
            with self.subTest(code=exit_code, swap=swap):
                program, plan, em = build(scan(exit_code, swap=swap))
                self.assertTrue(value_trace.signed(plan))
                visit = em.emit()
                self.assertIn(f"if {test} then", visit)
                # The read stays behind the continue decision, whichever way it is written.
                load = value_bounds.safety(em).split("theorem range5")[0]
                self.assertIn(f"(g2 : {'¬' if taken else ''}{test})", load)
                self.assertIn("BitVec.toInt_eq_toNat_cond", load)
                si = value_spec.Interface(em)
                rule = {10: "ge", 11: "lt", 12: "gt", 13: "le"}[exit_code]
                proofs = [value_segment.segment(si, s) for s in (plan.entry, *plan.bypass, *plan.body)]
                text = "\n".join(proofs)
                self.assertIn(f"ValueSigned.{rule} (.inr rfl) ?_ ?_", text)
                bang = "!" if exit_code in (10, 13) else ""
                self.assertIn(f"condHolds {exit_code}#4 (z1.fl.getD 0#4) = ({bang}decide {test})", text)
                self.assertIn("have order2 := g2", text)
                self.assertIn("ValueLoop.recorded", value_link.emit(si))
                self.assertIn(test, value_goals.emit(em))

    def test_preview_names_the_signed_order(self):
        program, plan, _ = build(scan())
        preview = value_trace.preview(program, ARRAY, plan)
        self.assertTrue(any("(i <ₛ xs.length)" in e.guard for e in preview.edges))
        program, plan, _ = build(scan(wide=1, exit_code=2))
        self.assertFalse(any("<ₛ" in e.guard for e in value_trace.preview(program, ARRAY, plan).edges))

    def test_narrow_select(self):
        abi = value_loop.ValueInterface((("xs", 32, 0, 1), ("k", 32, 2, None)), 0,
                                        ("i", "n"), "True", "xs.length - i")
        program, plan, em = build(select(10), abi)
        test = "((BitVec.ofNat 32 (a0[v0]?.getD 0).toNat).toInt < (BitVec.ofNat 32 a1.toNat).toInt)"
        self.assertIn(test, em.emit())
        si = value_spec.Interface(em)
        text = "\n".join(value_segment.segment(si, s) for s in plan.body)
        self.assertIn("ValueSigned.ge (.inl rfl) ?_ ?_", text)
        self.assertIn("BitVec.toInt_eq_toNat_cond", text)

    def test_unsigned_output_is_unchanged(self):
        """No signed decision: no signed rule, import or tactic in any module."""
        fn = SimpleNamespace(name="f", rows=scan(exit_code=2), pc=0x1000,
                             words=tuple(r.word for r in scan(exit_code=2)))
        program, plan, em = build(fn.rows)
        self.assertFalse(value_trace.signed(plan))
        si = value_spec.Interface(em)
        text = "\n".join([em.emit(), value_bounds.emit(em), value_bounds.safety(em), value_goals.emit(em),
                          *(value_segment.segment(si, s) for s in (plan.entry, *plan.bypass, *plan.body))])
        for word in ("toInt", "ValueSigned", "order2"):
            self.assertNotIn(word, text)

    def test_other_conditions_stay_refused(self):
        for bad in (4, 5, 6, 7):
            with self.subTest(code=bad), self.assertRaisesRegex(Gap, "unsupported comparison polarity"):
                build(scan(bad))
