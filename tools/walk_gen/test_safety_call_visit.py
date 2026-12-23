# SPDX-License-Identifier: Apache-2.0
"""Exercise visit and child binding with a different program and route."""
from types import SimpleNamespace as Spec
import unittest

from .program import Program
from .safety.call_visit import emit, leaf_mode
from .safety.loop_child import LoopInterface


class VisitTests(unittest.TestCase):
    def setUp(self):
        self.interface = LoopInterface(Program("CertiFFI.Programs.Sample"), "Route.Map", "audit",
                                       ("Example.Placement",), ("Example.Entry",))
        buf = Spec(name="input", reg=0, mode="r", writable=False, size=32, align=8, active="True")
        self.caller = Spec(symbol="outer", scalars=())
        self.child = Spec(symbol="read_word", buffers=[buf], loops=(), scalars=(), pre="p", post="q")
        self.plans = {
            "outer": Spec(spec=self.caller, depth=32, calls=((2, "read_word"),),
                          blocks=[Spec(start=0, end=2, kind="fall")]),
            "read_word": Spec(spec=self.child, calls=(), depth=0, returns=[3]),
        }
        self.row = dict(caller=0, target=1, word=2, depth=0, sp=0, guard=0, count=1,
                        args=[dict(reg=0, root=4, source="root", width=64, off=0, stride=0)],
                        windows=[dict(root=4, guard=0, span=dict(off=0, stride=0, size=32))])

    def roots(self, caller, depth):
        self.assertIs(caller, self.caller)
        self.assertEqual(depth, 32)
        return {0: dict(size=32), 4: dict(size=32, base="z.input", reg="bound",
                                          span="span", apart="apart")}

    def render(self, interior=False, row=None):
        return emit(self.interface, self.row if row is None else row, self.plans, (self.caller, self.child),
                    groups={}, leaves={"read_word"}, projections=self.roots, interior=interior)

    def test_route_and_prefix(self):
        self.assertEqual(leaf_mode(self.plans["read_word"], set()), "")
        text = self.render()
        for part in ("public import Example.Placement", "open Example.Entry", "Route.Map",
                     "audit c", "z.input + 0#64", "s.regs.gpr[3]", "prefix0 hc", "ReadWordScalar"):
            self.assertIn(part, text)
        with self.assertRaisesRegex(ValueError, "wrong prefix"):
            self.render(interior=True)
        self.plans["outer"].calls = ((0, "read_word"), (2, "read_word"))
        self.assertIn("To0_2.Reached", self.render(interior=True))

    def test_stale_facts(self):
        for key, value, message in (("guard", 1, "conditional call"), ("word", 1, "stale call"),
                                    ("sp", 1, "child frame"), ("depth", 32, "stale child depth")):
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, message):
                self.render(row=dict(self.row, **{key: value}))
        self.row["windows"][0]["span"]["size"] = 16
        with self.assertRaisesRegex(ValueError, "static register"):
            self.render()
