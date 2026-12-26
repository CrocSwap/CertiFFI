# SPDX-License-Identifier: Apache-2.0
import re
import unittest

from types import SimpleNamespace

from ..compose_cases import listing as code
from ..encodings import decode
from . import linked, matrix, witnesses, certification, value_bounds, value_goals, value_link, value_loop, value_segment, value_spec, value_trace, value_visit
from .compose import Gap
from .test_loop_paths import ret
from .value_bind import bind


class Bindings(unittest.TestCase):
    def test_a_counter_beside_a_value_that_goes_down(self):
        """count_up: i + 1 < 2^64 follows only from i + j. In steps of 2 the sum is not enough: j may pass 0."""
        for step, want in ((1, ["v1 + v0 ≤ a0.toNat"]), (2, [])):
            rows = code(("movz", 1, 0, 0, 0), ("cbz", 1, 4, 1), ("addImm", 1, 0, 0, step, 0), ("subImm", 1, 1, 1, step, 0),
                        ("jump", -3), ret)
            header = value_loop.ValueInterface((("x", 64, 1, None),), 0, ("i", "j"), "True", "j")
            with self.subTest(step=step):
                program = certification.plan(SimpleNamespace(name="count", rows=rows), header)
                em = value_visit.Emitter(program, header, value_trace.visits(program, header))
                self.assertEqual(value_bounds.candidates(em), want)
                source = "theorem other : True := by\n  trivial\n" + value_bounds.safety(em)
                at = source[:source.index("omega")].count("\n") + 1
                names = {"a0": "x", "v0": "i", "v1": "j"}
                error = "error: CertiFFI/Programs/M/Gen/Image.lean:{}:7: omega could not prove the goal:"
                self.assertEqual(matrix.open_ranges(source, error.format(at), names),
                                 [f"(i + {step}) < 2^64   (if j ≠ 0)"])
                # 2 ≤ j is false at the end of every such loop. The test before the step belongs to it.
                at = source[:source.rindex("omega")].count("\n") + 1
                self.assertEqual(matrix.open_ranges(source, error.format(at), names), [f"{step} ≤ j   (if j ≠ 0)"])
                self.assertEqual(matrix.open_ranges(source, error.format(2) + "\n" + error.format(at), names), [])
        text = matrix.summary(dict(stage="Gen.Image", status="command_failed", generated_error=True, open_ranges=["(i + 2) < 2^64"]))
        self.assertIn("could not show them:\n  (i + 2) < 2^64\nThe tool does not use your `invariant`", text)
        self.assertNotIn("Report Gen.Image.log", text)
        self.assertIn("in every round of the loop. The tool", text)
        text = matrix.summary(dict(stage="Gen.Image", status="command_failed", generated_error=True, open_ranges=["2 ≤ j   (if j ≠ 0)"]))
        self.assertIn("in every round of the loop in which the test behind it is true. The tool", text)
        text = matrix.summary(dict(stage="Gen.Image", status="command_failed", generated_error=True, open_ranges=["2 ≤ j   (if j ≠ 0)", "i < n"]))
        self.assertIn("is true. A line without a test must hold in every round. The tool", text)

    def test_digit_count(self):
        # The loop consumes four bits at a time. Zero has a separate return.
        for n, acc in [(1, 0), (3, 9)]:
            rows = code(("orr", 1, 0, 0, 0, 31, n), ("movz", 1, 0, 0, acc),
                        ("cbz", 1, 4, n), ("addImm", 1, acc, acc, 1, 0),
                        ("ubfm", 1, 1, 4, 63, n, n), ("cbnz", 1, (1 << 19)-2, n), ret)
            b = bind(rows, acc)
            self.assertEqual(b.carried, (n, acc))
            self.assertEqual(b.stable, ())
            header = value_loop.ValueInterface((("x", 64, 0, None),), acc,
                                               ("rest", "digits"), "True", "rest")
            fn = SimpleNamespace(name="counter", rows=rows)
            linked_fn = linked.Function(fn.name, 0x2000, tuple(row.word for row in rows),
                                        tuple(rows), (1,) * len(rows))
            concrete = witnesses.emit_witnesses({fn.name: linked_fn}, {fn.name: header},
                                                 "Test", "Demo")
            self.assertEqual(concrete.count("theorem witnessed"), 2)
            self.assertIn("(model 0).toNat", concrete)
            self.assertIn("(model 128).toNat", concrete)
            program = certification.plan(fn, header)
            self.assertEqual(program.skeleton, b)
            visit = value_trace.visits(program, header)
            preview = value_trace.preview(program, header, visit)
            em = value_visit.Emitter(program, header, visit)
            self.assertEqual(value_bounds.candidates(em), ["0 < v0", "v0 + v1 ≤ a0.toNat"])
            self.assertIn("(v1 + 1) < 2^64", value_bounds.safety(em))
            si = value_spec.Interface(em)
            spec = si.emit()
            link = value_link.emit(si)
            self.assertIn("ValueLoop.recorded", link)
            for segment in (visit.entry, *visit.bypass, *visit.body):
                proof = value_segment.segment(si, segment)
                self.assertIn(f"theorem segment{segment.index} ", proof)
                self.assertIn(f"exact segment{segment.index} ", link)
            self.assertIn(f"g[{acc}].toNat = y", spec)
            self.assertNotIn("Input s", spec)
            self.assertNotIn("rank", spec)
            goals = value_goals.emit(em)
            self.assertIn("bypassP0 : (a0.toNat = 0) → 0 = answer", goals)
            self.assertIn("rank ((v0 / 16), (v1 + 1)) < rank (v0, v1)", goals)
            self.assertNotIn("rest", goals)
            self.assertEqual(preview.initial, ("x", "0"))
            self.assertEqual(preview.bypass[0].outcome, "0")
            self.assertEqual(preview.edges[0].outcome, ("(rest / 16)", "(digits + 1)"))
            self.assertEqual(preview.edges[1].outcome, "(digits + 1)")
            self.assertIn("path0", certification.path_source(fn, program, finish=True))
            with self.assertRaisesRegex(Gap, "expected 2 carried values"):
                certification.plan(fn, value_loop.ValueInterface(header.arguments, acc,
                                                                 ("i",), "True", "i"))
            self.assertEqual({p.kind: p.cost for p in b.paths},
                             {"enter": 3, "skip": 4, "back": 3, "exit": 4})

    def test_sum_before_the_test_needs_ordered_ends(self):
        # for (;;) { s = lo + hi; if (lo >= hi) return s; if (xs[lo] == t) hi = lo; else lo++; }
        words = (0xd2800003, 0x14000005, 0xb8637804, 0x6b02009f, 0x540000e1, 0xaa0303e1, 0x8b030025, 0xeb03003f,
                 0x54ffff48, 0xaa0503e0, 0xd65f03c0, 0x91000463, 0x17fffffa)
        header = value_loop.ValueInterface((("xs", 32, 0, 1), ("t", 32, 2, None)), 0, ("lo", "hi"), "True", "hi - lo")
        for test, expected in ((0x54ffff48, ["v1 ≤ a0.length", "v0 ≤ v1"]),  # b.hi
                               (0x54ffff41, ["v1 ≤ a0.length"])):  # b.ne says nothing about the order
            with self.subTest(test=hex(test)):
                rows = [decode("ends", i, test if i == 8 else word) for i, word in enumerate(words)]
                program = certification.plan(SimpleNamespace(name="ends", rows=rows), header)
                em = value_visit.Emitter(program, header, value_trace.visits(program, header))
                self.assertEqual(value_bounds.candidates(em), expected)
                self.assertIn("(v1 + v0) < 2^64", value_bounds.safety(em))

    def test_no_order_of_the_ends_if_the_sum_is_bounded(self):
        # while (lo < hi) { if (xs[lo] == t) return lo + hi; hi /= 2; lo++; } ends with hi < lo for five elements.
        half = (0xd2800003, 0x14000006, 0xb8637804, 0x6b02009f, 0x540000e0, 0xd341fc21, 0x91000463, 0xeb01007f,
                 0x54ffff43, 0xd2800000, 0xd65f03c0, 0x8b010060, 0xd65f03c0)
        # The same with hi--. The sum comes after the test, so its goal has lo < hi as a premise.
        meet = (0xd2800003, 0x14000006, 0xb8637804, 0x6b02009f, 0x540000e0, 0xd1000421, 0x91000463, 0xeb01007f,
                 0x54ffff43, 0xd2800000, 0xd65f03c0, 0x8b010060, 0xd65f03c0)
        header = value_loop.ValueInterface((("xs", 32, 0, 1), ("t", 32, 2, None)), 0, ("hi", "lo"), "True", "hi")
        for words, count in ((half, 2), (meet, 1)):
            with self.subTest(words=len(words), count=count):
                rows = [decode("ends", i, word) for i, word in enumerate(words)]
                program = certification.plan(SimpleNamespace(name="ends", rows=rows), header)
                em = value_visit.Emitter(program, header, value_trace.visits(program, header))
                bounds = value_bounds.candidates(em)
                self.assertEqual(len(bounds), count, bounds)
                self.assertFalse(any(re.fullmatch(r"v\d ≤ v\d", bound) for bound in bounds), bounds)

    def test_missing_path_bindings(self):
        for role, dest, source, values, path in [
                ("stable", 0, 0, ("rest", "digits"), "enter"),
                ("carried", 8, 8, ("rest", "digits"), "enter"),
                ("return", 8, 3, ("rest",), "skip")]:
            with self.subTest(role=role):
                rows = code(("orr", 1, 0, 0, 0, 31, 3), ("movz", 1, 0, 0, 0),
                            ("cbz", 1, 4, 3), ("addImm", 1, dest, source, 1, 0),
                            ("ubfm", 1, 1, 4, 63, 3, 3), ("cbnz", 1, (1 << 19)-2, 3), ret)
                abi = value_loop.ValueInterface((("x", 64, 0, None),), 8,
                                                values, "True", "rest")
                binding = bind(rows, abi.result)
                program = SimpleNamespace(rows=rows, skeleton=binding, paths=binding.paths)
                with self.assertRaisesRegex(Gap, f"missing {role} value for x8.*{path} path"):
                    value_trace.visits(program, abi)

    def test_header_test(self):
        rows = code(("movz", 1, 0, 0, 2), ("cbz", 1, 4, 0),
                    ("addShift", 1, 0, 1, 0, 2, 2), ("subImm", 1, 0, 0, 1, 0),
                    ("jump", (1 << 26)-3), ret)
        b = bind(rows, 2)
        self.assertEqual((b.head, b.carried, b.stable), (1, (2, 0), (1,)))

    def test_choice_cost(self):
        from .value_visit import Emitter, tree
        rows = code(("movz", 1, 0, 0, 2), ("cbz", 1, 4, 0),
                    ("addShift", 1, 0, 1, 0, 2, 2), ("subImm", 1, 0, 0, 1, 0),
                    ("jump", -3), ret)
        abi = value_loop.ValueInterface((("x", 64, 0, None), ("delta", 64, 1, None)),
                                        2, ("sum", "n"), "True", "n")
        program = certification.plan(SimpleNamespace(rows=rows), abi)
        plan = value_trace.visits(program, abi)
        text = Emitter(program, abi, plan).emit()
        self.assertIn("if (v1 = 0) then (.inl v0, 2) else (.inr ((v0 + a1.toNat), (v1 - 1)), 4)", text)
        with self.assertRaisesRegex(Gap, "incomplete"):
            tree(plan.body[:1])

    def test_load_uses_prior_guard_only(self):
        # The loaded lane controls the branch after the read, so it cannot
        # supply a premise for the read's own range proof.
        rows = code(("movz", 1, 0, 0, 3), ("subsShift", 1, 0, 1, 0, 3, 31),
                    ("condBranch", 5, 2), ("ldrReg", 0, 3, 3, 1, 0, 4),
                    ("cbz", 0, 3, 4), ("addImm", 1, 3, 3, 1, 0),
                    ("jump", -5), ret)
        abi = value_loop.ValueInterface((("xs", 32, 0, 1),), 3, ("i",), "True", "i")
        program = certification.plan(SimpleNamespace(rows=rows), abi)
        em = value_visit.Emitter(program, abi, value_trace.visits(program, abi))
        spec = value_spec.Interface(em).emit()
        self.assertIn("Input s a0 →", spec)
        self.assertIn("g[0] = s.regs.gpr[0]", spec)
        self.assertNotIn("Sorted", spec)
        link = value_link.emit(value_spec.Interface(em))
        self.assertIn("a0.length ≤ 2^55 → Goals", link)
        self.assertIn("by have := inp.low; omega", link)
        self.assertNotIn("Sorted", link)
        load = value_bounds.safety(em).split("theorem range5")[0]
        self.assertIn("(g2 : (v0 < a0.length))", load)
        self.assertNotIn("g4", load)
        self.assertNotIn("getD", load)


class SingleValue(unittest.TestCase):
    def test_facts_about_one_carried_value_are_read_as_naturals(self):
        """GCC 13.3: i = n; while (i != 0) { i--; if (xs[i] == 0) break; } return i;"""
        rows = code(("orr", 1, 0, 0, 0, 31, 2), ("orr", 1, 0, 1, 0, 31, 0), ("cbz", 1, 4, 0),
                    ("subImm", 1, 0, 0, 1, 0), ("ldrReg", 1, 0, 3, 1, 2, 1),
                    ("cbnz", 1, (1 << 19)-3, 1), ret)
        abi = value_loop.ValueInterface((("xs", 64, 0, 1),), 0, ("i",), "True", "i")
        fn = linked.Function("last", 0x2000, tuple(r.word for r in rows), tuple(rows), (1,) * len(rows))
        program = certification.plan(fn, abi)
        em = value_visit.Emitter(program, abi, value_trace.visits(program, abi))
        self.assertEqual(value_bounds.candidates(em), ["v0 ≤ a0.length"])
        # omega drops a fact whose type is the abbreviation Values. Each
        # arithmetic step first states it at type Nat.
        closure = value_bounds.emit(em)
        self.assertEqual(closure.count("(try dsimp only) <;> (try simp only [Values] at *) <;> omega"), 2)
        ranges = value_bounds.safety(em)
        self.assertEqual(re.findall(r"theorem (range\w+)", ranges), ["range3_0", "range4_1"])
        self.assertEqual(ranges.count("theorem range"),
                         ranges.count("all_goals ((try simp only [Values] at *) <;> omega)"))
        self.assertNotIn("all_goals omega", closure + ranges)
        image = certification.value_modules("Test", "Demo", fn, abi, program)["Image"]
        self.assertEqual(image.count("simp only [bound, Values] at hb"), 3)
        self.assertNotIn("simp only [bound] at hb", image)
        self.assertIn("have inside4 : (v0 - 1) < a0.length := by omega", image)
        # A zero test after a load names the loaded value and closes without simp,
        # which would rewrite the default element in the goal but not in g5.
        self.assertEqual(image.count("rw [beq_eq_false_iff_ne.mpr g5] <;> rfl"), 1)
        self.assertEqual(image.count("rw [beq_iff_eq.mpr g5] <;> rfl"), 1)
        self.assertEqual(image.count("eq4, d4, BitVec.toNat_ushiftRight"), 2)
        self.assertNotIn("simp [g5]", image)
        self.assertIn("simp [g2]", image)

    def test_zero_test_of_a_loaded_element(self):
        """CBZ and CBNZ, 64 bits accepted from the recorded fact, 32 bits refused."""
        def image(tag, sf):
            # The loop stops at the first zero element. CBZ leaves, CBNZ stays.
            leave = [("cbz", sf, 3, 3), ("addImm", 1, 0, 0, 1, 0), ("jump", -5)] if tag == "cbz" else \
                [("cbnz", sf, 2, 3), ("jump", 3), ("addImm", 1, 0, 0, 1, 0), ("jump", -6)]
            rows = code(("orr", 1, 0, 0, 0, 31, 4), ("movz", 1, 0, 0, 0), ("subsShift", 1, 0, 1, 0, 0, 31),
                        ("condBranch", len(leave) + 2, 9), ("ldrReg", sf, 0, 3, 1, 4, 3), *leave, ret)
            abi = value_loop.ValueInterface((("xs", 64 if sf else 32, 0, 1),), 0, ("i",), "True", "xs.length - i")
            fn = linked.Function("f", 0x2000, tuple(r.word for r in rows), tuple(rows), (1,) * len(rows))
            return certification.value_modules("Test", "Demo", fn, abi, certification.plan(fn, abi))["Image"]
        for tag in ("cbz", "cbnz"):
            with self.subTest(tag=tag, bits=64):
                text = image(tag, 1)
                self.assertEqual(text.count("rw [beq_iff_eq.mpr g5] <;> rfl"), 1)
                self.assertEqual(text.count("rw [beq_eq_false_iff_ne.mpr g5] <;> rfl"), 1)
                self.assertNotIn("simp [g5]", text)
            with self.subTest(tag=tag, bits=32), self.assertRaisesRegex(Gap, "narrow zero test"):
                image(tag, 0)
