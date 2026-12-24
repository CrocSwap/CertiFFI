# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .function_live import emit_clear, emit_live


def node(name, *children):
    return SimpleNamespace(spec=SimpleNamespace(symbol=name), calls=tuple(enumerate(children)))


class LivePlacementTests(unittest.TestCase):
    def test_shared_descendant(self):
        root = node("ct_root", "ct_left", "ct_right", "ct_right")
        children = (node("ct_left", "ct_shared"), node("ct_right", "ct_shared"), node("ct_shared"))
        plans = {p.spec.symbol: p for p in (root, *children)}
        text = emit_clear(root, plans)
        self.assertIn("CtRootLive", text)
        self.assertEqual(text.count("separateText "), 4)
        self.assertEqual(text.count("have okCtShared"), 1)
        self.assertEqual(text.count("⟨?_, okCtShared⟩"), 2)
        self.assertIn("⟨?_, okCtLeft, okCtRight⟩", text)
        self.assertIn("decide (k < 2^23 ∧", text)
        self.assertIn("[Shared.Offset stop k] (h : outside k = true) : Clear stop", text)
        self.assertIn("(Shared.locate CtShared.listing + 4 * CtShared.listing.count ≤ k ∨ k + 4 ≤ Shared.locate CtShared.listing)", text)
        self.assertEqual(emit_live(root, plans).count("theorem childClear_CtShared "), 1)

    def test_clear_decision_size_counts_distinct_ranges(self):
        for count in (31, 32, 36):
            leaves = [node(f"ct_leaf_{i}") for i in range(count - 1)]
            names = [p.spec.symbol for p in leaves]
            root = node("ct_root", *names, *names)
            text = emit_clear(root, {p.spec.symbol: p for p in [root, *leaves]})
            self.assertEqual(text.count("separateText "), count)
            self.assertEqual(text.count("set_option synthInstance.maxSize"), 2 if count >= 32 else 0)
            if count >= 32:
                self.assertIn("set_option synthInstance.maxSize 512 in\ndef outside", text)
                self.assertIn("set_option synthInstance.maxSize 512 in\ntheorem clearAt", text)

    def test_no_incomplete_or_recursive_call_graph(self):
        root = node("ct_root", "ct_child")
        plans = {"ct_root": root}
        with self.assertRaises(ValueError):
            emit_clear(root, plans)
        plans["ct_child"] = node("ct_child", "ct_root")
        with self.assertRaises(ValueError):
            emit_clear(root, plans)
