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
        with self.assertRaisesRegex(LoopGap, "unguarded"):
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
