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
        self.assertIn("stop.toNat + 4 ≤ 2^55", text)
        self.assertIn("Standalone.CtShared.Live.origin.toNat + 4 * CtShared.count", text)
        self.assertEqual(emit_live(root, plans).count("theorem childClear_CtShared "), 1)

    def test_no_incomplete_or_recursive_call_graph(self):
        root = node("ct_root", "ct_child")
        plans = {"ct_root": root}
        with self.assertRaises(ValueError):
            emit_clear(root, plans)
        plans["ct_child"] = node("ct_child", "ct_root")
        with self.assertRaises(ValueError):
            emit_clear(root, plans)
