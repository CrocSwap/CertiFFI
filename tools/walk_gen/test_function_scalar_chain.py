# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .encodings import Row
from .function_scalar_chain import emit_scalar_chain
from .function_schedule import Schedule
from .function_spec import Buffer, FunctionSpec, Loop


class ScalarChainTests(unittest.TestCase):
    def setUp(self):
        args = (Buffer("r", 0, 32, "w", 8), Buffer("a", 1, 32, "r", 8),
                Buffer("b", 2, 32, "r", 8))
        spec = FunctionSpec("ct_pair", args, 16, ("r",))
        self.fixed = Schedule(spec, 16, (), (0,), (2,))
        loop = replace(spec, symbol="ct_repeat", buffers=args[:2],
                       loops=(Loop(0, "n", "Inv"),))
        self.loop = Schedule(loop, 32, ((0, "ct_pair"),), (0, 1), (2,))
        self.plans = {p.spec.symbol: p for p in (self.fixed, self.loop)}
        self.rows = [Row(0, "orr", (), "next", (i+1,)) for i in range(2)]
        self.rows.append(Row(0, "ret", (30,), "indirect", ()))

    def test_fixed_cost(self):
        text = emit_scalar_chain(self.fixed, self.plans, self.rows)
        self.assertIn("def bodyCost (_z : Args) : Nat := 2", text)
        self.assertIn("run.append last", text)
        self.assertEqual(text.count("(bodyCost z+1)"), 2)
        self.assertNotIn("target :", text)
        self.assertNotIn("∃ n", text)

    def test_forward_counted(self):
        self.rows[0] = Row(0, "bl", (1,), "call", (1, 1))
        text = emit_scalar_chain(self.loop, self.plans, self.rows)
        self.assertNotIn("def bodyCost", text)
        self.assertIn("(target : Standalone.CtPair.Placed plan)", text)
        self.assertIn("rows target bl start", text)
        self.assertIn("Returns E P z.p0 z.stack 32 u t", text)
        self.assertEqual(text.count("(bodyCost z+1)"), 2)
        with self.assertRaisesRegex(ValueError, "child"):
            emit_scalar_chain(self.loop, {}, self.rows)

    def test_malformed_schedules(self):
        for p in (replace(self.fixed, returns=()), replace(self.fixed, returns=(1,)),
                  replace(self.fixed, depth=32), replace(self.loop, calls=self.loop.calls * 2),
                  replace(self.fixed, spec=replace(self.fixed.spec, result=("x0",)))):
            with self.assertRaises(ValueError):
                emit_scalar_chain(p, self.plans, self.rows)
