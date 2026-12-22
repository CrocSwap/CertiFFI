# SPDX-License-Identifier: Apache-2.0
"""Composition tests on synthetic graphs."""
from types import SimpleNamespace
import unittest

from .encodings import Row
from .record_region import emit_recorded_region


def render(edges, heads):
    rows = [Row(0, "condBranch", (), "branch", (edges[i], i + 1))
            if i in edges else Row(0, "nop", (), "next", (i + 1,)) for i in range(9)]
    rows.append(Row(0, "ret", (30,), "indirect", ()))
    loops = tuple(SimpleNamespace(head=i) for i in heads)
    plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example", loops=loops))
    return emit_recorded_region(plan, rows)


class RecordRegionTests(unittest.TestCase):
    def test_serial(self):
        t = render({3: 1, 8: 6}, [1, 6])
        self.assertEqual(t.count("RecordedContract.dowhile"), 2)
        self.assertIn("hGap0_1 : RecordedContract plan E scope", t)
        self.assertIn("namespace CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtExampleRecordedRegion", t)
        self.assertIn("theorem region_contract ", t)

    def test_skip(self):
        self.assertIn("RecordedContract.guarded SkipCond0", render({1: 6, 5: 2}, [2]))

    def test_skip_over_tail(self):
        t = render({1: 8, 5: 2}, [2])
        self.assertIn("RecordedContract.branch SkipCond0", t)
        self.assertIn("hAfter0 : RecordedContract plan E scope", t)

    def test_nested(self):
        t = render({4: 3, 7: 2}, [2, 3])
        self.assertEqual(t.count("RecordedContract.dowhile"), 2)
        self.assertIn("RecordedContract.seq hFirst hRest", t)

    def test_missing_loop(self):
        with self.assertRaisesRegex(ValueError, "inventory"):
            render({3: 1}, [])
