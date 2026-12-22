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


class CountedRegionTests(unittest.TestCase):
    def render(self, calls, *, forward=False):
        from .record_region import counted_region
        from .render import EmitConfig, Span
        rows = [Row(0, "nop", (), "next", (i+1,)) for i in range(11)]
        rows[2] = Row(0, "bl", (), "call", (-30, 3))
        rows[3] = Row(0, "condBranch", (), "branch", (1, 4))
        rows[8] = Row(0, "condBranch", (), "branch", (6, 9))
        rows[10] = Row(0, "ret", (30,), "indirect", ())
        if forward:
            rows[0] = Row(0, "cbz", (), "branch", (4, 1))
        return counted_region(EmitConfig("Owner", "Owner"),
                              Span("Example", "example", 44, 11, "", "", ""), 0, rows, calls)

    def test_child_cost(self):
        text = self.render({2: 8})
        self.assertEqual(text.count("RecordedContractN.dowhile"), 2)
        self.assertIn("Inv0 N0 11 hBack0 hExit0", text)
        self.assertIn("Inv1 N1 3 hBack1 hExit1", text)
        self.assertIn("(1 + (((N0+1)*11) + (2 + (((N1+1)*3) + 1))))", text)
        self.assertNotIn("RecordedContract plan", text)

    def test_bad_edges(self):
        for calls in ({2:0}, {2:True}, {2:1, 8:1}, {}):
            with self.assertRaisesRegex(ValueError, "child costs"):
                self.render(calls)
        with self.assertRaisesRegex(ValueError, "unexpected control flow"):
            self.render({2:4}, forward=True)
