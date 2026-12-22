# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace

from .record_nested import Bind, world
from .record_nested_body import _joins, _wrapped, nested_body


class NestedTests(unittest.TestCase):
    def test_site(self):
        p = SimpleNamespace(spec=SimpleNamespace(symbol="ct_parent", frame=48),
                            depth=112, calls=((3, "ct_child"),))
        site = Bind("", "Ready c t", ("h.input",))
        text = world(p, "Test.Parent", "ct_child", 32, {3: site}, ["Test.Contract"], "")
        self.assertIn("c.sp - 64#64", text)
        self.assertIn("atSnap ctx.parent t u", text)
        self.assertIn("ctx.ready.memory.filled ctx.sep snap", text)
        self.assertIn("bind_3 (snap := t)", text)
        with self.assertRaisesRegex(ValueError, "inventory"):
            world(p, "Test.Parent", "ct_child", 32, {4: site}, [], "")
        with self.assertRaisesRegex(ValueError, "footprint"):
            world(p, "Test.Parent", "ct_child", 80, {3: site}, [], "")

    def test_edges(self):
        term = "(Scope.block0 (by decide))"
        self.assertEqual(_wrapped(term, r"\(Scope\.block", "recent"),
                         "(RecordedContract.recent ctx.snap.1 " + term + ")")
        self.assertEqual(_joins("run 4 (by decide) eng.site h.pre", "", {4: None}, {}),
                         "run 4 (by decide) (ctx.site4 h) h.pre")
        with self.assertRaisesRegex(ValueError, "unexpected child"):
            _joins("run 3 (by decide) eng.site h.pre", "", {4: None}, {})

    def test_missing_return(self):
        with self.assertRaisesRegex(ValueError, "missing return"):
            nested_body("Parent", [], {}, {}, {}, {}, 4)

    def test_byte_leaf(self):
        from .record_leaf_site import leaf_site, attach_bytes
        leaf = SimpleNamespace(spec=SimpleNamespace(symbol="ct_leaf"), returns=(19,), depth=0, calls=())
        parent = SimpleNamespace(spec=SimpleNamespace(symbol="ct_caller"), calls=((6, "ct_leaf"),))
        args = (parent, leaf, 6, ("h.dest", "h.src"), "decode", ("proof", "forget", "post"))
        out = leaf_site(*args)
        for token in ("bind_6", "snapshotCallExact", "leafExact", "rows 19", "snapshotLeaf", "snap one"):
            self.assertIn(token, out)
        leaf.depth = 16
        with self.assertRaisesRegex(ValueError, "direct leaf"):
            leaf_site(*args)
        self.assertIn("recorded_decode ctx kernel im", attach_bytes("call", "calls.decode t h"))

    def test_incomplete_leaf_coverage(self):
        from .record_leaf_site import byte_sites
        p = SimpleNamespace(calls=((1, "ct_x"), (2, "ct_y")))
        spec = SimpleNamespace(leaves={}, child="ct_x")
        with self.assertRaisesRegex(ValueError, "uncovered"):
            byte_sites(p, spec, {"ct_x": object()})
