# SPDX-License-Identifier: Apache-2.0
"""Synthetic spill layouts, independent of any linked image."""
from types import SimpleNamespace
import unittest

from .encodings import Row
from .function_spills import schedule


def row(tag, *fields):
    return Row(0, tag, fields, "fall", ())


class SpillTests(unittest.TestCase):
    def setUp(self):
        self.plan = SimpleNamespace(
            spec=SimpleNamespace(frame=32), calls=((1, "child"),), returns=(4,),
            blocks=(SimpleNamespace(idx=0, start=0, end=2),
                    SimpleNamespace(idx=1, start=2, end=4)))
        self.rows = [
            row("stpPre", 1, 124, 30, 31, 29), row("strU", 1, 3, 31, 23),
            row("ldrU", 1, 3, 31, 23), row("ldpPost", 1, 4, 30, 31, 29)]
        self.fields = [({"hWr_0", "hWr_1"}, ()), ({"hRead_2", "hRead_3"}, ())]

    def test_pair_and_single(self):
        stores, saves, loads, writes = schedule(self.plan, self.rows, self.fields)
        self.assertEqual(stores, {0: (0, 16), 1: (24, 8)})
        self.assertEqual(saves, {0: (29, 30), 1: (23,)})
        self.assertEqual(loads, {2: 1, 3: 0})
        self.assertFalse(writes)

    def test_reject_bad_schedules(self):
        for i, bad in ((0, row("stpPre", 1, 126, 30, 31, 29)),
                       (1, row("strU", 1, 1, 31, 23)),
                       (2, row("ldrU", 1, 2, 31, 23)),
                       (2, row("ldrU", 1, 3, 31, 8)),
                       (3, row("ldpPost", 1, 4, 29, 31, 30))):
            with self.subTest(change=bad), self.assertRaises(ValueError):
                rows = self.rows.copy()
                rows[i] = bad
                schedule(self.plan, rows, self.fields)

    def test_split_frame(self):
        self.plan.spec.frame = 96
        self.plan.blocks[0].end = self.plan.blocks[1].start = 3
        self.plan.blocks[1].end = 6
        self.plan.returns = (6,)
        self.rows[2:2] = [row("subImm", 1, 31, 31, 64, 0), row("addImm", 1, 31, 31, 64, 0)]
        self.fields[1] = ({"hRead_4", "hRead_5"}, ())
        self.assertEqual(schedule(self.plan, self.rows, self.fields)[0], {0: (64, 16), 1: (88, 8)})
        self.rows[3] = row("addImm", 1, 31, 31, 32, 0)
        with self.assertRaises(ValueError):
            schedule(self.plan, self.rows, self.fields)

    def test_narrow_outputs(self):
        self.plan.blocks[1].end = 7
        self.plan.returns = (7,)
        self.rows[2:2] = [row("strbU", 3, 8, 9), row("strU", 0, 4, 8, 9),
                          row("stp", 0, 3, 10, 8, 9)]
        self.fields[1] = ({"hWr_2", "hWr_3", "hWr_4", "hRead_5", "hRead_6"}, ())
        self.assertEqual(schedule(self.plan, self.rows, self.fields)[3], {2: 1, 3: 4, 4: 8})

    def test_single_block_leaf(self):
        self.plan.calls = ()
        self.plan.blocks = (SimpleNamespace(idx=0, start=0, end=4),)
        self.rows[0] = row("stpPre", 1, 124, 21, 31, 20)
        self.rows[3] = row("ldpPost", 1, 4, 21, 31, 20)
        fields = [(self.fields[0][0] | self.fields[1][0], ())]
        self.assertEqual(schedule(self.plan, self.rows, fields)[2], {2: 1, 3: 0})
        self.plan.calls = ((1, "child"),)
        with self.assertRaises(ValueError):
            schedule(self.plan, self.rows, fields)

    def test_external_write_needs_separation(self):
        self.plan.blocks[0].end = self.plan.blocks[1].start = 3
        self.plan.blocks[1].end = 5
        self.plan.returns = (5,)
        self.rows.insert(2, row("stp", 1, 0, 9, 0, 8))
        self.fields = [({"hWr_0", "hWr_1", "hWr_2"}, ()), ({"hRead_3", "hRead_4"}, ())]
        stores, saves, _, _ = schedule(self.plan, self.rows, self.fields)
        self.assertEqual(stores[2], (None, 16))
        self.assertNotIn(2, saves)

    def test_standalone_renderer(self):
        from .function_spec import FunctionSpec
        from .function_spills import render_spills

        spec = FunctionSpec("ct_leaf", (), 0, ("x0",))
        rows = (Row(0, "addImm", (1, 0, 0, 1, 0), "next", (1,)),
                Row(0, "ret", (30,), "indirect", ()))
        kernel = SimpleNamespace(rows={"ct_leaf": rows},
                                 frames={"ct_leaf": 0}, edges={})
        args = kernel, {"ct_leaf": 0}, [spec]
        for roots in ([], ["ct_leaf", "ct_leaf"], ["unknown"]):
            with self.assertRaises(ValueError):
                render_spills(*args, roots=roots)
        result = render_spills(*args, roots=["ct_leaf"])
        self.assertIn("theorem restore", result["Card/CTKernel/Standalone/CtLeafSpills.lean"])
