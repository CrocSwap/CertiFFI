# SPDX-License-Identifier: Apache-2.0
"""Signed decisions of a value loop keep their machine meaning."""
from types import SimpleNamespace
import unittest

from ..compose_cases import listing as code
from . import (certification, linked, value_bounds, value_goals, value_link, value_loop, value_segment,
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


def bottom(guard=("subsImm", 1, 31, 1, 0, 0), skip=13, latch=1):
    """GCC -O1: a signed guard against the empty array, then a bottom test for the last index."""
    return code(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0), guard, ("condBranch", 7, skip),
                ("ldrReg", 1, 0, 3, 1, 3, 2), ("cbz", 1, 5, 2), ("addImm", 1, 0, 0, 1, 0),
                ("subsShift", 1, 0, 0, 0, 1, 31), ("condBranch", -4, latch),
                ("orr", 1, 0, 1, 0, 31, 0), ret)


ARRAY = value_loop.ValueInterface((("xs", 64, 0, 1),), 3, ("i",), "True", "i")


def modules(rows, abi=ARRAY):
    fn = linked.Function("f", 0x2000, tuple(row.word for row in rows), tuple(rows), (1,) * len(rows))
    return certification.value_modules("Test", "Demo", fn, abi, certification.plan(fn, abi))


def build(rows, abi=ARRAY):
    program = certification.plan(SimpleNamespace(rows=rows), abi)
    plan = value_trace.visits(program, abi)
    em = value_visit.Emitter(program, abi, plan)
    return program, plan, em


class SignedOrder(unittest.TestCase):
    def test_branch_polarity_and_operand_order(self):
        # The last two continue while i ≤ length and read one element too far.
        # Their text is checked here. Lean rejects their read, as it must.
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

    def test_unsigned_program_has_no_signed_text(self):
        """No signed decision: no signed rule, import or tactic in the module."""
        program, plan, em = build(scan(exit_code=2))
        self.assertFalse(value_trace.signed(plan))
        image = modules(scan(exit_code=2))["Image"]
        for word in ("toInt", "ValueSigned", "order2"):
            self.assertNotIn(word, image)
        self.assertEqual(value_bounds.candidates(em), [])
        signed = modules(scan())["Image"]
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.ValueSigned\n", signed)
        self.assertEqual(signed.count("import CertiFFI.Card.Entry.CallSafety.ValueSigned"), 1)

    def test_head_tested_index_stays_below_the_length(self):
        """The read is proved from the generated bound, not from the author's invariant."""
        for exit_code, swap in ((10, False), (13, True)):
            program, plan, em = build(scan(exit_code, swap=swap))
            self.assertEqual(value_bounds.candidates(em), ["v0 ≤ a0.length"])
            closure = value_bounds.emit(em)
            self.assertEqual(closure.count("(try simp only [Values, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat] at *)"), 2)
            self.assertIn("simp only [Values, BitVec.toInt_eq_toNat_cond", value_bounds.safety(em))
        # A nonzero start or a comparison with a scalar proposes nothing.
        rows = list(scan())
        program, plan, em = build(code(("movz", 1, 0, 1, 3), *[tuple([r.tag, *r.fields]) for r in rows[1:]]))
        self.assertEqual(value_bounds.candidates(em), [])

    def test_unchanged_length_register(self):
        """The entry proves the register from the caller's length, the body from the previous visit."""
        for exit_code in (10, 2):
            with self.subTest(code=exit_code):
                image = modules(scan(exit_code))["Image"]
                facts = [x.strip() for x in image.splitlines() if "= BitVec.ofNat 64 a0.length := by" in x]
                self.assertEqual(len(facts), 2)
                entry, body = facts
                self.assertRegex(entry, r"have val1 : z\d+\.g\[1\] = .* := by "
                                 r"rw \[← inp\.len, BitVec\.ofNat_toNat, BitVec\.setWidth_eq\] <;> simp \[origin, eq0")
                self.assertRegex(body, r"have val1 : .* := by simp \[origin, reg")
                self.assertNotIn("inp.len", body)
                # The other unchanged register, the pointer, needs no such step.
                self.assertEqual(image.count("rw [← inp.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]"), 1)

    def test_register_computed_from_the_length_is_refused(self):
        """A bound such as n - 1 or n / 2, computed once before the loop, has no entry proof."""
        rest = (("condBranch", 5, 10), ("ldrReg", 1, 3, 3, 1, 0, 4), ("cbz", 1, 3, 4),
                ("addImm", 1, 3, 3, 1, 0), ("jump", -5), ret)
        for bound in (("subImm", 1, 5, 1, 1, 0), ("addImm", 1, 5, 1, 1, 0), ("ubfm", 1, 1, 1, 63, 1, 5)):
            rows = code(bound, ("movz", 1, 0, 0, 3), ("subsShift", 1, 0, 5, 0, 3, 31), *rest)
            with self.subTest(bound=bound), self.assertRaisesRegex(Gap, "X5 keeps a value computed from the length"):
                modules(rows)
        # A copy of the length in another register is the length.
        rows = code(("orr", 1, 0, 1, 0, 31, 5), ("movz", 1, 0, 0, 3), ("subsShift", 1, 0, 5, 0, 3, 31), *rest)
        self.assertIn("g[5] = BitVec.ofNat 64 a0.length := by rw [← inp.len", modules(rows)["Image"])

    def test_narrow_width_in_every_order(self):
        """Text only: the fixture's counter has no bound, so its module is not a Lean case."""
        abi = value_loop.ValueInterface((("xs", 32, 0, 1), ("k", 32, 2, None)), 0,
                                        ("i", "n"), "True", "xs.length - i")
        x, k = "(BitVec.ofNat 32 (a0[v0]?.getD 0).toNat).toInt", "(BitVec.ofNat 32 a1.toNat).toInt"
        for cond, test, shown in ((10, f"({x} < {k})", "(xs[i] <ₛ32 k)"), (11, f"({x} < {k})", "(xs[i] <ₛ32 k)"),
                                  (12, f"({k} < {x})", "(k <ₛ32 xs[i])"), (13, f"({k} < {x})", "(k <ₛ32 xs[i])")):
            with self.subTest(cond=cond):
                program, plan, em = build(select(cond), abi)
                self.assertIn(test, em.emit())
                self.assertNotIn("BitVec.ofNat 64 (a0", em.emit())
                rule = ("ge", "lt", "gt", "le")[cond - 10]
                si = value_spec.Interface(em)
                text = "\n".join(value_segment.segment(si, s) for s in plan.body)
                self.assertIn(f"ValueSigned.{rule} (.inl rfl) ?_ ?_", text)
                preview = value_trace.preview(program, abi, plan)
                self.assertTrue(any(shown in e.guard for e in preview.edges), [e.guard for e in preview.edges])

    def test_constant_guard_and_equality_latch(self):
        abi = value_loop.ValueInterface((("xs", 64, 0, 1),), 0, ("i",), "True", "xs.length - i")
        program, plan, em = build(bottom(), abi)
        visit = em.emit()
        self.assertIn("if ((BitVec.ofNat 64 0).toInt < (BitVec.ofNat 64 a0.length).toInt) then (.inr", visit)
        self.assertIn("(if (a0.length = (v0 + 1)) then (.inl a0.length", visit)
        # The read needs the index strictly inside, from the guard and the latch.
        self.assertEqual(value_bounds.candidates(em), ["v0 < a0.length"])
        self.assertIn("simp only [Values, BitVec.toInt_eq_toNat_cond", value_bounds.emit(em))
        si = value_spec.Interface(em)
        text = "\n".join(value_segment.segment(si, s) for s in (plan.entry, *plan.bypass, *plan.body))
        self.assertIn("ValueSigned.le (.inr rfl) ?_ ?_", text)
        self.assertIn("ValueSigned.ne (.inr rfl) ?_ ?_", text)
        self.assertIn("FlagValue.arithmetic true z1.g[1] 0#64", text)
        self.assertIn("(stack : BitVec 64)", text)
        self.assertIn("simp only [bound, Values] at hb", text)
        self.assertRegex(text, r"condHolds 1#4 \(z\d+\.fl\.getD 0#4\) = \(!decide \(a0\.length = \(v0 \+ 1\)\)\)")
        self.assertIn("import CertiFFI.Card.Entry.CallSafety.ValueSigned\n", modules(bottom(), abi)["Image"])

    def test_constant_compare_shapes(self):
        abi = value_loop.ValueInterface((("xs", 64, 0, 1),), 0, ("i",), "True", "xs.length - i")
        # SUBS with a result register and a comparison of the stack pointer have no value form.
        for guard in (("subsImm", 1, 4, 1, 0, 0), ("subsImm", 1, 31, 31, 0, 0)):
            with self.subTest(guard=guard), self.assertRaises(ValueError):
                build(bottom(guard), abi)

    def test_other_conditions_stay_refused(self):
        for bad in (4, 5, 6, 7):
            with self.subTest(code=bad), self.assertRaisesRegex(Gap, "unsupported comparison polarity"):
                build(scan(bad))
