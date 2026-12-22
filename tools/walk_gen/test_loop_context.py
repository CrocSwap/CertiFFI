# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
import unittest

from .function_schedule import Schedule
from .function_spec import FunctionSpec, Loop, LoopScope, Scalar
from .loop_context import resolve_loop


class LoopContextTests(unittest.TestCase):
    def resolve(self, count="n", invariant="I", exit_relation="", **kwargs):
        loop = Loop(1, count, invariant, exit_relation, scope=LoopScope(**kwargs))
        spec = FunctionSpec("example", (), 0, (), (Scalar("n", 4, 32),), (loop,))
        return resolve_loop(Schedule(spec, 0, (), (), (3,)), loop)

    def test_resolve_and_rebind(self):
        for expr, expected in [("n", "z.x4.toNat"), ("n / 64", "z.x4.toNat / 64"),
                               ("n%64", "z.x4.toNat % 64")]:
            c = self.resolve(expr, "I n", "leave n", binders=(("u", "State"),))
            self.assertEqual(c.count, f"({expected})")
            self.assertEqual(c.binders, "(z : Args) (u : State)")
            self.assertIn("let n := z.x4.toNat", c.invariant)
            self.assertIn("I n :", c.invariant)
            self.assertIn("leave n :", c.exit_relation)
            self.assertNotEqual(c.invariant, self.resolve(expr, "J n").invariant)

    def test_instance_order(self):
        types = (("T", "Type"), ("law", "Law T"), ("x", "T"))
        c = self.resolve(4, binders=types, instances=("law",))
        self.assertEqual(c.binders, "(z : Args) (T : Type) [law : Law T] (x : T)")
        for invalid in (("law", "law"), ("n",)):
            with self.assertRaisesRegex(ValueError, "loop instance"):
                self.resolve(4, binders=types, instances=invalid)

    def test_direction(self):
        c = self.resolve(16, "I k", "Q k", ascending=True, bindings=(("k", "z.x4"),))
        for s in (c.invariant, c.exit_relation):
            self.assertIn("let k := z.x4", s)
            self.assertIn("(16 : Nat) - 1 - remainingRank", s)
        self.assertEqual(self.resolve(0).exit_relation, "")
        self.assertNotIn("remainingRank", self.resolve(1).invariant)

    def test_missing_context_and_bad_names(self):
        loop = Loop(1, 1, "I")
        spec = FunctionSpec("example", (), 0, (), loops=(loop,))
        p = Schedule(spec, 0, (), (), (3,))
        for bad in (loop, replace(loop, head=2, scope=LoopScope())):
            with self.assertRaises(ValueError):
                resolve_loop(p, bad)
        for count in ("m", "n+n", "n / 0", "n / 64 + 1", "z.x4", -1):
            with self.assertRaises(ValueError):
                self.resolve(count)
        for name in ("z", "plan", "n", "loc", "2"):
            with self.assertRaises(ValueError):
                self.resolve(binders=((name, "Nat"),))
