# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from types import SimpleNamespace
from unittest import TestCase

from walk_gen.function_spec import Buffer, FunctionSpec
from .record_entry import emit_entry_grant


class EntryTests(TestCase):
    def setUp(self):
        self.roles = ("secret", "message", "data", "constants")
        self.args = (Buffer("secret", 1, 32, "r", 1), Buffer("message", 2, 32, "r", 1),
                     Buffer("data", 3, 32, "r", 1, active="flag ≠ 0"),
                     Buffer("constants", None, 256, "r", 1, base="table", rodata_offset="layout.sha256KOff"))
        self.spec = FunctionSpec("ct_outer", self.args, 256, ("x0",))
        self.children = SimpleNamespace(owner="Example.Frame", calls={9: None, 12: None})

    def render(self, spec=None, roles=None):
        plan = SimpleNamespace(spec=spec or self.spec, calls=((9, "child"), (12, "next")))
        return emit_entry_grant(plan, self.children, roles or self.roles)

    def test_live_grant(self):
        out = self.render()
        self.assertIn("p.locals.write 0 256", out)
        self.assertIn("x.storeCoverage.span wr p.aligned", out)
        self.assertIn("x.user.hasNdata_iff.mpr active", out)
        self.assertIn("LocalFrame (Indexed.access route)", out)
        self.assertIn("Load.layout.sha256K_in", out)
        self.assertIn("loc9 := by first | same_base", out)
        self.assertIn("loc12 := by first | same_base", out)
        self.assertEqual(out.count("Envelope.innerArg"), 3)
        self.assertNotIn("ctFullScope", out)

    def test_reject_wrong_role(self):
        for i, fields in ((0, {"mode": "w"}), (1, {"size": 16}), (2, {"active": "True"}),
                          (3, {"rodata_offset": "layout.gTableOff"})):
            args = list(self.args)
            args[i] = replace(args[i], **fields)
            with self.assertRaises(ValueError):
                self.render(replace(self.spec, buffers=tuple(args)))
        with self.assertRaises(ValueError):
            self.render(roles=("message", "secret", "data", "constants"))
        self.children.calls[17] = None
        with self.assertRaisesRegex(ValueError, "unlinked"):
            self.render()
