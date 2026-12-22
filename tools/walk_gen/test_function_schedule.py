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
