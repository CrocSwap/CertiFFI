# SPDX-License-Identifier: Apache-2.0
"""Register allocation and flag provenance in loops with computed bounds."""
import unittest

from ..test_typed_spec import listing
from .array_fold import analyze, emit
from .compose import compose
from .typed_spec import Interface


def end_loop(*, width=1, length=1, cursor=2, limit=3, data=1, count=False):
    load = ("ldrbPost", 1, cursor, data) if width == 1 else ("ldrPost", 1, 8, cursor, data)
    update = [("subsImm", 1, 31, data, 0, 0), ("csinc", 1, 0, 1, 0, 0)] if count else [
        ("eorShift", 1, 0, data, 0, 0, 0)]
    body = [load, *update, ("subsShift", 1, 0, limit, 0, cursor, 31)]
    rows = listing(("cbz", 1, 6 + len(body), length),
                   ("orr", 1, 0, 0, 0, 31, cursor),
                   ("addShift", 1, 0, length, width.bit_length()-1, 0, limit),
                   ("movz", 1, 0, 0, 0), *body,
                   ("condBranch", -len(body), 1), ("ret", 30),
                   ("orr", 1, 0, length, 0, 31, 0), ("jump", -2))
    return compose(rows, inputs={0: "ptr", length: "n"}, count_reg=length)


class ComputedBounds(unittest.TestCase):
    def test_entry_and_latch_use_different_pointer_registers(self):
        for cursor in (2, 8, 15):
            for reverse in (False, True):
                with self.subTest(cursor=cursor, reverse=reverse):
                    left, right = (1, 0) if reverse else (0, 1)
                    rows = listing(("orr", 1, 0, 0, 0, 31, cursor),
                                   ("subsShift", 1, 0, right, 0, left, 31),
                                   ("condBranch", 7, 0), ("movz", 1, 0, 0, 0),
                                   ("ldrPost", 1, 8, cursor, 3),
                                   ("eorShift", 1, 0, 3, 0, 0, 0),
                                   ("subsShift", 1, 0, cursor, 0, 1, 31),
                                   ("condBranch", -3, 1), ("ret", 30),
                                   ("movz", 1, 0, 0, 0), ("jump", -2))
                    program = compose(rows, inputs={0: "ptr", 1: "limit"})
                    text = emit(analyze(program, Interface(0, 0, 1, end=True)))
                    self.assertEqual(text.count("have now : v0.g[0]"), 2)
                    self.assertEqual(text.count(f"have now : v5.g[{cursor}]"), 2)
                    self.assertEqual(text.count("have swap :"), 4 if reverse else 2)

    def test_byte_length_before_load(self):
        for length, cursor, limit, data in ((1, 2, 3, 1), (5, 6, 7, 5), (1, 3, 9, 4)):
            p = end_loop(length=length, cursor=cursor, limit=limit, data=data)
            text = emit(analyze(p, Interface(0, 0, length, width=1)))
            self.assertIn(f"have scaled : s.regs.gpr[{length}] = BitVec.ofNat 64 xs.length", text)
            self.assertIn("rw [← inp.len, BitVec.ofNat_toNat", text)

    def test_word_scale_retained(self):
        text = emit(analyze(end_loop(width=8), Interface(0, 0, 1)))
        self.assertIn("<<< (3 : Nat)", text)

    def test_comparison_feeding_select_is_not_countdown(self):
        for data, cursor, limit in ((1, 2, 3), (11, 7, 10), (5, 4, 8)):
            p = end_loop(width=8, count=True, data=data, cursor=cursor, limit=limit)
            self.assertEqual((p.skeleton.comparison, p.skeleton.test), (7, 8))
            plan = analyze(p, Interface(0, 0, 1))
            self.assertEqual(plan.update("a", "x"), "(if !((x) == 0#64) then (a) else ((a) + 1#64))")
            text = emit(plan)
            self.assertNotIn("Loop.countdown64", text)
            self.assertNotIn("1#4 flags", text)
            self.assertIn("have pred6", text)
            self.assertIn("FlagValue.select_eq baseRegs pc sp", text)
            self.assertIn("chooseStep v5.g (site img 6)", text)
            self.assertNotIn("FlagValue.select_eq v5.g", text)
            self.assertIn("Loop.cmpZero v6.g", text)


class AffineComparisons(unittest.TestCase):
    def test_countdown_and_pointer_end(self):
        from .loop_stop import Guard
        for width in (32, 64):
            for n in (0, 1, 7, 31, (1 << (width-5)) - 1):
                self.assertEqual(Guard(width, 3, True).first_false(64, 8, 64+8*n), n)
                self.assertEqual(Guard(width, 12, True).first_false(n+1, -1, 1, signed=True), n)
                self.assertEqual(Guard(width, 13, False).accepts(n, 0), n > 0)
                self.assertEqual(Guard(width, 11, True).accepts(n, 1), n == 0)
                self.assertEqual(Guard(width, 1, True).first_false(0, 1, n), n)
            with self.assertRaisesRegex(ValueError, "before wrap"):
                Guard(width, 1, True).first_false(0, 2, 5)

    def test_predicate_and_first_exit(self):
        from .loop_stop import Guard
        for width in (32, 64):
            sign = 1 << (width-1)
            def signed(x):
                return (x+sign) % (2*sign) - sign
            for code in range(16):
                for taken in (False, True):
                    guard = Guard(width, code, taken)
                    for x in (0, 1, sign-1, sign, 2*sign-1):
                        for y in (0, 1, sign-1, sign, 2*sign-1):
                            delta = signed(x) - signed(y)
                            truth = (x == y, x >= y, signed(delta) < 0,
                                     not -sign <= delta < sign, x > y, delta >= 0, delta > 0, True)
                            want = truth[code//2] != (code % 2 == 1 and code != 15)
                            self.assertEqual(guard.accepts(x, y), want == taken)
                    for rev in (False, True):
                        for a, step, b in ((-17, 3, 4), (17, -2, -2), (sign-10, 1, -3),
                                           (-sign+10, -1, 3), (0, 0, 0)):
                            for i in range(24):
                                x = a + step*i
                                if not -sign <= x < sign:
                                    break
                                if not guard.accepts(*((b,x) if rev else (x,b))):
                                    self.assertEqual(guard.first_false(a, step, b, signed=True,
                                                                       reverse=rev), i)
                                    break


class GuardProvenance(unittest.TestCase):
    def test_postincrement_ordered_span(self):
        from .loop_skeleton import discover
        rows = listing(("subsShift", 1, 0, 1, 0, 0, 31), ("condBranch", 4, 2),
                       ("ldrPost", 1, 8, 0, 4), ("subsShift", 1, 0, 1, 0, 0, 31),
                       ("condBranch", -2, 3), ("ret", 30))
        shape = discover(rows)
        self.assertEqual((shape.kind, shape.step, shape.comparison), ("pointer-end", 8, 3))
        rows[0] = listing(("subsShift", 1, 0, 0, 0, 1, 31))[0]
        with self.assertRaisesRegex(ValueError, "ordered bypass"):
            discover(rows)

    def test_signed_positive_guard_and_biased_countdown(self):
        from .loop_skeleton import discover
        for cond, bound in ((11, 1), (13, 0)):
            def rows(reg):
                return listing(("subsImm", 1, 31, reg, bound, 0), ("condBranch", 6, cond),
                               ("addImm", 1, 9, 1, 1, 0), ("ldrPost", 1, 8, 0, 4),
                               ("subImm", 1, 9, 9, 1, 0), ("subsImm", 1, 31, 9, 1, 0),
                               ("condBranch", -3, 12), ("ret", 30))
            shape = discover(rows(1))
            self.assertEqual(shape.trips, "X9 - 1")
            with self.assertRaisesRegex(ValueError, "different count"):
                discover(rows(2))


class RegisterCountdown(unittest.TestCase):
    def test_count_is_independent_of_select_flags(self):
        for count, cursor, data in ((1, 2, 8), (5, 3, 9), (7, 11, 12)):
            for pos in range(4):
                body = [("ldrPost", 1, 8, cursor, data),
                        ("subsImm", 1, 31, data, 0, 0), ("csinc", 1, 0, 1, 0, 0)]
                body.insert(pos, ("subImm", 1, count, count, 1, 0))
                rows = listing(("cbz", 1, 9, count), ("orr", 1, 0, 0, 0, 31, cursor),
                               ("movz", 1, 0, 0, 0), *body, ("cbnz", 1, -4, count),
                               ("ret", 30), ("movz", 1, 0, 0, 0), ("ret", 30))
                p = compose(rows, inputs={0: "ptr", count: "n"}, count_reg=count)
                plan = analyze(p, Interface(0, 0, count))
                text = emit(plan)
                self.assertEqual(text.count("Loop.countdown64"), 2)
                self.assertEqual(text.count(f"(!cbzIsZero 1#1 {count} "), 2)
                self.assertIn("FlagValue.select_eq", text)
                self.assertIn("then (a) else ((a) + 1#64)", plan.update("a", "x"))

    def test_reject_wrong_width_stride_or_condition_register(self):
        for sf, delta, reg in ((0, 1, 1), (1, 2, 1), (1, 1, 4)):
            with self.subTest(sf=sf, delta=delta, reg=reg), self.assertRaises(ValueError):
                rows = listing(("cbz", 1, 7, 1), ("movz", 1, 0, 0, 7),
                               ("ldrPost", 1, 8, 0, 4), ("subImm", 1, 1, 1, delta, 0),
                               ("addShift", 1, 0, 4, 0, 7, 7), ("cbnz", sf, -3, reg),
                               ("ret", 30), ("movz", 1, 0, 0, 7), ("ret", 30))
                p = compose(rows, inputs={0: "ptr", 1: "n"}, count_reg=1)
                analyze(p, Interface(0, 7, 1))
