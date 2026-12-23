# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from unittest import TestCase

from .encodings import Row
from .linked import Linked
from .linked_cost import costs, emit_costs
from .program import Program


class LinkedCostTests(TestCase):
    def setUp(self):
        self.program = Program("CertiFFI.Programs.Sample", ("child",), "outer",
                               fixed=(("outer", (3,)),), counted=("child",))
        mov = Row(0, "movz", (0, 0, 2, 2), "next", (1,))
        call = Row(0, "bl", (), "call", (8, 2))
        branch = Row(0, "condBranch", (0, 1), "branch", (0, 3))
        ret = Row(0, "ret", (30,), "indirect", ())
        barrier = Row(0, "sb", (), "next", (5,))
        guard = Row(0, "cbz", (0, 3, 2), "branch", (3, 1))
        body = Row(0, "subs", (), "next", (2,))
        rows = {"outer": (mov, call, branch, ret, barrier),
                "child": (guard, body, replace(branch, targets=(1, 3)), ret)}
        self.kernel = Linked(None, {}, rows, {("outer", 1): "child"}, {})

    def test_nested(self):
        self.assertEqual(costs(self.program, self.kernel),
                         {("child", 2): 6, ("outer", None): 3*(3+6)+1})
        self.assertIn("def Outer : Nat := 28", emit_costs(self.program, self.kernel))

    def test_incomplete(self):
        with self.assertRaisesRegex(ValueError, "loop bounds"):
            costs(replace(self.program, fixed=()), self.kernel)
        with self.assertRaisesRegex(ValueError, "call graph"):
            costs(self.program, replace(self.kernel, edges={}))

    def test_bad_count(self):
        rows = self.kernel.rows
        mov, call, loop, *tail = rows["outer"]
        for n in (0, 1):
            rows["outer"] = (replace(mov, fields=(0, 0, n, 2)), call,
                             replace(loop, targets=(n, 3)), *tail)
            with self.assertRaisesRegex(ValueError, "MOVZ"):
                costs(self.program, self.kernel)

    def test_recursion(self):
        self.kernel.edges["outer", 1] = "outer"
        with self.assertRaisesRegex(ValueError, "recursive"):
            costs(replace(self.program, roots=(), counted=()), self.kernel)
