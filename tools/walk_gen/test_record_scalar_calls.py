# SPDX-License-Identifier: Apache-2.0
import unittest
from types import SimpleNamespace as Obj

from .record_scalar_calls import _sites, _locals, _header, _walk, _windows, _project, _branch


class ScalarCallTests(unittest.TestCase):
    def setUp(self):
        self.head = """theorem example (im : Code E base) (i : Nat) (site : i = 1 ∨ i = 3)
    (dst : t.g[0] = t.sp + BitVec.ofNat 64 (8*k)) (src : t.g[1] = t.sp + BitVec.ofNat 64 a) :
    Contract E (pcAt base i) (pcAt base (i+1)) (atSnap s t) (atSnap s u)"""
        self.buffers = [Obj(reg=i, size=32, align=8, writable=i == 0) for i in range(2)]
        self.child = Obj(spec=Obj(symbol="ct_sc_test", buffers=self.buffers, scalars=[]),
                         depth=0, calls=[])

    def test_reached_inventory(self):
        scheduled = {1:"a", 3:"a"}
        seen = set()
        self.assertEqual(_sites(self.head, scheduled, seen), ("i", [1,3], "a"))
        self.assertEqual(seen, {1,3})
        for plan, used in ((scheduled, seen), ({1:"a"}, set()), ({1:"a", 3:"b"}, set())):
            with self.assertRaises(ValueError):
                _sites(self.head, plan, used)
        branch = _branch("CtExample", "CtScTest", "i", [1,3], 7)
        self.assertEqual(branch.count("world.code.bl "), 2)
        self.assertIn("SnapshotReturn.ofWalk", branch)

    def test_stack_operands(self):
        local = _locals(self.head)
        self.assertEqual(local, {0: ("dst", "(8*k)"), 1: ("src", "a")})
        sig = _header(self.head, "example", "CtExample", local, self.buffers)
        self.assertIn("aligneda : 8 ∣ a", sig)
        self.assertIn("RecordedContract plan E P", sig)
        self.assertNotIn("srcSpan", sig)
        text = _windows(self.child, self.head, local)
        self.assertIn("LeafAccess", text)
        self.assertIn("Standalone.slices", text)
        self.assertIn("leafAccess", _walk(self.child, 7))
        self.child.depth = 48
        with self.assertRaises(ValueError):
            _windows(self.child, self.head, local)
        text = _windows(self.child, self.head+" live.nested access 80 2 (by decide)", local)
        self.assertIn("grant.slice 2 48", text)
        self.assertIn("frameApart", text)
        self.assertIn("leafExact", _walk(self.child, 7))

    def test_unbound_reads_and_nested_plan(self):
        sig = _header(self.head, "example", "CtExample", {}, self.buffers)
        self.assertIn("srcSpan : SpanAt P t.g[1] 32 8", sig)
        self.child.calls = [(2, "ct_sc_foo"), (7, "ct_sc_foo")]
        text = _walk(self.child, 9)
        self.assertEqual(text.count("childClear_CtScFoo"), 1)
        self.assertIn("Sequence.body", text)
        with self.assertRaises(ValueError):
            _project("multiply", "unrelated")
