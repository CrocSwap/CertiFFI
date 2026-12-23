# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from types import SimpleNamespace
import unittest

from .encodings import Row
from .function_schedule import schedules
from .function_spec import FunctionSpec, Loop


class ScheduleTests(unittest.TestCase):
    def setUp(self):
        ret = Row(0, "ret", (), "indirect", ())
        call = Row(0, "bl", (), "call", (4, 1))
        back = Row(0, "cbz", (), "branch", (0, 2))
        self.kernel = SimpleNamespace(
            rows={"parent": (call, back, ret), "child": (ret,)},
            frames={"parent": 16, "child": 0}, edges={("parent", 0): "child"},
            depth=lambda name: 16 if name == "parent" else 0)
        self.parent = FunctionSpec("parent", (), 16, (), loops=(Loop(0, 2, "Inv"),))
        self.child = FunctionSpec("child", (), 0, ())

    def test_back_edge_and_call(self):
        plan = schedules(self.kernel, {"parent": 0, "child": 16}, (self.parent, self.child))
        self.assertEqual(plan["parent"].calls, ((0, "child"),))
        self.assertEqual(plan["parent"].returns, (2,))

    def test_reject_mismatches(self):
        for change, addr in (({"frame": 0}, 16), ({"loops": ()}, 16), ({}, 20)):
            with self.subTest(change=change, addr=addr), self.assertRaises(ValueError):
                schedules(self.kernel, {"parent": 0, "child": addr},
                          (replace(self.parent, **change), self.child))

    def test_live_frame_at_call_and_unreachable_barrier(self):
        ret = self.kernel.rows["child"][0]
        rows = (Row(0, "subImm", (1, 31, 31, 32, 0), "next", (1,)),
                Row(0, "bl", (), "call", (8, 2)),
                Row(0, "subImm", (1, 31, 31, 1, 1), "next", (3,)),
                Row(0, "addImm", (1, 31, 31, 1, 1), "next", (4,)),
                Row(0, "addImm", (1, 31, 31, 32, 0), "next", (5,)),
                ret, Row(0, "sb", (), "next", (7,)))
        self.kernel.rows["parent"] = rows
        self.kernel.edges = {("parent", 1): "child"}
        self.kernel.frames = {"parent": 4128, "child": 2016}
        spec = replace(self.parent, frame=4128, loops=())
        plan = schedules(self.kernel, {"parent": 0, "child": 32},
                         (spec, replace(self.child, frame=2016)))
        self.assertEqual(plan["parent"].depth, 4128)

    def test_halfword_stack_writeback_at_call(self):
        from .compose_cases import listing
        self.kernel.rows = {
            "parent": listing(("ldrhPost", -16, 31, 1), ("bl", 3),
                              ("ldrhPost", 16, 31, 2), ("ret", 30)),
            "child": listing(("subImm", 1, 31, 31, 16, 0),
                             ("addImm", 1, 31, 31, 16, 0), ("ret", 30))}
        self.kernel.edges = {("parent", 1): "child"}
        self.kernel.frames["child"] = 16
        with self.assertRaisesRegex(ValueError, "unsupported SP writeback"):
            schedules(self.kernel, {"parent": 0, "child": 16},
                      (replace(self.parent, loops=()), replace(self.child, frame=16)))
