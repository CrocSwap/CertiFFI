# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from . import local_dispatch
from .compose import Gap
from .test_local_values import program, loop, MASK, LOAD, STORE


def header(**kwargs):
    fields = dict(inputs=(0, 1), result=0, length=None, frame=16,
                  input_bits=(64, 64), result_bits=64, scalar_inputs={0: "x0", 1: "x1"})
    return SimpleNamespace(**(fields | kwargs))


class LocalDispatchTests(unittest.TestCase):
    def test_plan(self):
        rows, _ = program(*loop(), MASK, LOAD)
        self.assertTrue(local_dispatch.matches(rows))
        plan = local_dispatch.plan(rows, header())
        self.assertEqual(plan.skeleton.depth, 16)
        self.assertEqual(plan.skeleton.count, 2)
        self.assertEqual([p.cost for p in plan.paths], [2, 4, 8])

    def test_wrong_frame_or_header(self):
        rows, _ = program(*loop(), MASK, LOAD)
        for bad in [header(frame=0), header(frame=32), header(length=2), header(result=1),
                    header(inputs=(1, 0)), header(input_bits=(64, 32)), header(result_bits=32)]:
            with self.assertRaises(Gap):
                local_dispatch.plan(rows, bad)

    def test_different_store(self):
        rows, _ = program(*loop((*STORE[:-1], 2)), MASK, LOAD)
        self.assertFalse(local_dispatch.matches(rows))
        with self.assertRaises(Gap):
            local_dispatch.plan(rows, header())

    def test_linked_reduction(self):
        from dataclasses import replace
        rows, _ = program(*loop(), MASK, LOAD)
        p = local_dispatch.plan(rows, header())
        source = local_dispatch.reduction(rows, header(), p)
        for part in ("(img : Image)", "path2.finish", "Versions.Effect",
                     "stackScope s", "def scalarValue", "theorem prove"):
            self.assertIn(part, source)
        self.assertNotIn("def stackScope", source)
        self.assertNotIn("img : BitVec 64", source)
        with self.assertRaisesRegex(Gap, "stale"):
            local_dispatch.reduction(rows, header(), replace(p, paths=()))
