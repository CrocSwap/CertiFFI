# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest

from .record_registry import Flow, Path, register


class RegistryTests(unittest.TestCase):
    def setUp(self):
        self.plans = {s: Obj(calls=calls, spec=Obj(loops=loops)) for s, calls, loops in (
            ("body", (), (1,)), ("chain", (1,), ()), ("loop", (1,), (2,)), ("other", (3,), (1,)))}
        self.families = {s: "a" if s != "other" else "b" for s in self.plans}
        self.path = Path({}, (), {}, {})

    def registry(self, *providers):
        return register(self.plans, self.plans, self.families, ("a",), providers)

    def test_schedule_and_composition(self):
        self.assertEqual(self.registry(), {"loop": {}})
        flow = Flow({}, {}, "")
        self.assertEqual(self.registry({"loop": flow}, {"loop": self.path}),
                         {"loop": {Path: self.path, Flow: flow}})

    def test_direct_caller(self):
        def select(roots, *direct):
            return register(self.plans, roots, self.families, ("a",), (), scope_callers=direct)
        self.assertEqual(select(("chain",), "chain"), {"chain": {}})
        self.assertEqual(select(("loop",), "chain"), {"loop": {}})
        for bad in ("body", "loop", "other", "unknown"):
            with self.assertRaises(ValueError):
                select((), bad)

    def test_bad_registration(self):
        for providers in (({"loop": self.path}, {"loop": self.path}), ({"loop": None},),
                          ({"other": self.path},), ({"unknown": self.path},)):
            with self.assertRaises(ValueError):
                self.registry(*providers)
