# SPDX-License-Identifier: Apache-2.0
"""Counted call joins use the live child cost and the real fall-through."""
from dataclasses import replace
import unittest

from .safety.loop import infer_loops, LoopGap
from .safety.loop_visit import costs, emit_join
from .test_safety_loop import count_up, countdown, ins, listing


class TestJoin(unittest.TestCase):
    def setUp(self):
        self.rows = count_up()
        self.effects = {2: {11, 12, 31}}
        self.loop, = infer_loops(self.rows, preserves=self.effects)

    def test_back_and_exit(self):
        c = costs(self.rows, self.loop, child_steps={2: 9})
        self.assertEqual((c.first, c.length, c.back, c.last), (2, 9, 5, 4))
        self.assertEqual(c.total, 1 + 4*(1 + 9 + 4))

    def test_prior_call(self):
        rows = listing(ins("bl", 11), ins("movz", 1, 0, 3, 7),
                       ins("bl", 7), ins("subImm", 1, 7, 7, 1, 0),
                       ins("cbnz", 1, 2, 7), ins("ret", 30))
        loop, = infer_loops(rows, preserves={0: set(), 2: {7}})
        with self.assertRaisesRegex(LoopGap, "word 0"):
            costs(rows, loop, child_steps={2: 3})
        c = costs(rows, loop, child_steps={0: 6, 2: 3})
        self.assertEqual((c.first, c.back, c.last, c.total), (7, 2, 2, 22))

    def test_unsupported(self):
        for n in (0, 1, -3, True, 4.0, None):
            with self.assertRaisesRegex(LoopGap, "child cost"):
                costs(self.rows, self.loop, child_steps={2: n})
        for calls in ((), (2, 4)):
            with self.assertRaisesRegex(LoopGap, "one BL"):
                costs(self.rows, replace(self.loop, calls=calls), child_steps={2: 9})
        loop, = infer_loops(countdown(), preserves={})
        with self.assertRaisesRegex(LoopGap, "one BL"):
            costs(countdown(), loop, child_steps={})
        rows = self.rows.copy()
        rows[4] = replace(rows[4], flow="branch", targets=(7, 5))
        with self.assertRaisesRegex(LoopGap, "early exit"):
            costs(rows, self.loop, child_steps={2: 9})

    def emit(self, **kwargs):
        params = dict(child_steps={2: 9}, preserves=self.effects, name="loop1",
                      value="valueAt a", memory="memAt ptr", facts="facts",
                      row="row", values="values", active="active", pre="pre",
                      post="post", result="result", start="exact init",
                      invoke="  exact call i hi t u hLoop",
                      again="exact back i hi t u hLoop src dst out visit",
                      leave="exact last i hi t u hLoop src dst out visit")
        return emit_join(self.rows, self.loop, **(params | kwargs))

    def test_render(self):
        text = self.emit()
        for part in ["(memAt ptr) u acc ∧ (valueAt a) acc i", "length := 9",
                     "back := 5", "last := 4", "+ 28#64", "row.word = 2",
                     "row.count = 4", "LoopVisit.join loop1Schedule"]:
            self.assertIn(part, text)
        self.assertEqual(text.count("let p := hLoop.reached"), 3)

    def test_stale(self):
        self.rows = count_up(step=4)
        with self.assertRaisesRegex(LoopGap, "stale recurrence"):
            self.emit()

    def test_missing(self):
        for field in ("value", "memory", "facts", "pre", "post", "start", "invoke",
                      "again", "leave"):
            with self.assertRaisesRegex(ValueError, "missing"):
                self.emit(**{field: " "})

    def test_dynamic_copy_and_skip(self):
        self.rows = listing(ins("cbz", 0, 6, 2), ins("orr", 0, 0, 2, 0, 31, 12),
                            ins("bl", 10), ins("addImm", 1, 11, 11, 8, 0),
                            ins("subsImm", 0, 12, 12, 1, 0),
                            ins("condBranch", 2, 1), ins("ret", 30))
        self.loop, = infer_loops(self.rows, preserves=self.effects)
        c = costs(self.rows, self.loop, child_steps={2: 9})
        self.assertEqual((c.skip, c.first, c.back, c.last), (1, 2, 3, 3))
        with self.assertRaisesRegex(ValueError, "symbolic duration"):
            _ = c.total
        with self.assertRaisesRegex(ValueError, "count expression"):
            self.emit()
        with self.assertRaisesRegex(ValueError, "segment proof"):
            self.emit(count="n")
        text = self.emit(count="n", skip="exact bypass hZero")
        self.assertIn("LoopVisit.guarded loop1Schedule 1", text)
        self.assertIn("row.count = (n)", text)
        self.assertIn("intro hPositive", text)
        self.assertIn("exact bypass hZero", text)

    def test_spurious_bypass(self):
        with self.assertRaisesRegex(ValueError, "no bypass"):
            self.emit(skip="exact bypass")
        with self.assertRaisesRegex(ValueError, "count expression"):
            self.emit(count="n")

    def test_counted_child(self):
        c = costs(self.rows, self.loop, child_steps={}, counted=True)
        self.assertIsNone(c.length)
        with self.assertRaisesRegex(ValueError, "symbolic duration"):
            _ = c.total
        text = self.emit(counted=True, child_steps={}, post="resultAt")
        self.assertIn("LoopCounted.join", text)
        self.assertIn("relation := (resultAt)", text)
        self.assertNotIn("length :=", text)
        self.assertEqual(text.count("i hi spent t u hLoop n src dst out visit"), 2)
        self.assertEqual(text, self.emit(counted=True, post="resultAt"))

    def test_counted_prior_call_requires_cost(self):
        rows = listing(ins("bl", 11), ins("movz", 1, 0, 3, 7),
                       ins("bl", 7), ins("subImm", 1, 7, 7, 1, 0),
                       ins("cbnz", 1, 2, 7), ins("ret", 30))
        loop, = infer_loops(rows, preserves={0: set(), 2: {7}})
        with self.assertRaisesRegex(LoopGap, "word 0"):
            costs(rows, loop, child_steps={}, counted=True)
        c = costs(rows, loop, child_steps={0: 6}, counted=True)
        self.assertEqual(c.first, 7)
        self.assertIsNone(c.length)

    def test_named_visit_schedule(self):
        body, proof = self.emit(value=None, memory=None, schedule="loopData s")
        self.assertIn("inv := (facts)", body)
        self.assertNotIn("∃ acc", body)
        self.assertIn("loop1Schedule : LoopVisit.Schedule := (loopData s)", proof)
        with self.assertRaisesRegex(ValueError, "missing"):
            self.emit(memory=None)
