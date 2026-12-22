# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
from unittest import TestCase

from .indexed_mixed import emit_linked_result, emit_mixed_plan


def row(tag, *fields):
    return SimpleNamespace(tag=tag, fields=fields, word=0)


class MixedTests(TestCase):
    def setUp(self):
        self.head = SimpleNamespace(symbol="ct_outer")
        self.inner = SimpleNamespace(symbol="ct_inner")
        self.rows = [row("sb"), row("bl", 42), row("addImm"), row("ret", 30), row("sb")]
        self.kernel = SimpleNamespace(rows={"ct_outer": self.rows}, edges={("ct_outer", 1): "ct_inner"})

    def render(self):
        return emit_mixed_plan(self.kernel, self.head, (self.inner,), {})

    def test_linked_and_placed(self):
        modules = self.render()
        self.assertEqual(len(modules), 5)
        plan = modules["EnvelopePlan"]
        self.assertIn("CtOuter.listing :: Indexed.texts", plan)
        self.assertIn("omitPC (Indexed.access c)", plan)
        self.assertIn("j.val = 1 ∨ j.val = 3 ∨ excluded", modules["EnvelopeReplay"])
        self.assertIn("slots 3 (by decide)⟩, slots 1 (by decide)", modules["EnvelopeDispatch"])
        self.assertIn("exact Indexed.prefixes l tail", modules["EnvelopePlanDispatch"])
        self.assertIn("EnvelopePlan.dispatch u", modules["EnvelopeLinked"])
        self.assertIn("Gen.CtOuter.count", modules["EnvelopeLinked"])

    def test_conflicting_rows(self):
        for index, replacement in [(1, row("sb")), (2, row("bl", 11)), (3, row("ret", 17)),
                                   (4, row("addImm")), (2, row("ldrbU"))]:
            with self.subTest(index=index, row=replacement):
                self.kernel.rows["ct_outer"] = self.rows[:index] + [replacement] + self.rows[index+1:]
                with self.assertRaises(ValueError):
                    self.render()

    def test_unplaced(self):
        for edges in ({}, {("ct_outer", 0): "ct_inner"}, {("ct_outer", 1): "ct_else"}):
            self.kernel.edges = edges
            with self.assertRaisesRegex(ValueError, "missing linked child"):
                self.render()
        with self.assertRaisesRegex(ValueError, "ambiguous mixed deck"):
            emit_mixed_plan(self.kernel, self.head, (self.head,), {})

    def test_consumer(self):
        files = {"Card/CTKernel/Standalone/CtInnerBodyBinding.lean": "entry"}
        text = emit_linked_result(self.kernel, self.head, self.inner, files)
        self.assertIn("Standalone.CtInnerBodyBinding", text)
        self.assertIn("Inner.recorded_atEntry hs (route := context a s)", text)
        self.assertIn("Inner.A.recorded_entryBodies hf hs (route := context a s) rfl ctx x perms", text)
        self.assertIn("linkedContract (fun x core acc => recordedChild hf hs ctx x core acc)", text)
        self.assertIn("recordedContract (F := F) hf hs ctx ⟨x,core⟩ acc", text)
        self.assertIn("recordedResult hf hs Shared.ctx (Shared.x i) (Shared.core i) (Shared.acc i)", text)
        self.assertNotIn("Inner.RecordedBodies", text)
        self.assertNotIn("(forms :", text)
        self.assertIn("CtSignResult Replay.limit", text)
        for missing in ({}, {"Card/CTKernel/Standalone/CtInnerEntryReturn.lean": "entry"}):
            with self.assertRaisesRegex(ValueError, "missing recorded body binding"):
                emit_linked_result(self.kernel, self.head, self.inner, missing)
        with self.assertRaisesRegex(ValueError, "unexpected envelope child"):
            emit_linked_result(self.kernel, self.head, self.head, files)
