# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
from unittest import TestCase

from .record_entry_return import emit_entry_return


class ReturnTests(TestCase):
    def setUp(self):
        self.plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_child"),
                                    calls=((3, "local"), (9, "body")))
        self.children = SimpleNamespace(owner="Example.Inner", calls={3: SimpleNamespace(site="Key.InitSite")})
        self.edges = {("ct_entry", 11): "ct_child", ("ct_child", 3): "local", ("ct_child", 9): "body"}

    def render(self):
        return emit_entry_return(self.plan, "ct_entry", self.children, self.edges)

    def test_same_entry(self):
        src = self.render()
        self.assertIn("pcAt (envBase witnessLayout) 12", src)
        self.assertIn("grant.children k pr.image start p pr.init", src)
        self.assertIn("Scope.ofIndexed hc grant.stores root", src)
        self.assertIn("recorded_returns scope grant.frame children", src)
        self.assertIn("run.widen dataInFull", src)
        self.assertNotIn("ChildRuns plan", src)

    def test_unknown_child(self):
        self.edges["ct_entry", 11] = "ct_other"
        with self.assertRaisesRegex(ValueError, "linked entry call"):
            self.render()
        self.edges["ct_entry", 11] = "ct_child"
        self.edges["ct_child", 9] = "other"
        with self.assertRaisesRegex(ValueError, "unlinked child"):
            self.render()
