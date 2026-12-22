# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace as Obj
import unittest
from .record_point_calls import _ready, _point_rule


class PointProjectionTests(unittest.TestCase):
    def setUp(self):
        self.child = Obj(depth=64,spec=Obj(symbol="ct_inner",
            buffers=[Obj(name="dst",reg=0,active="True",writable=True,size=32,align=8)]))
        self.decl = "(dst : t.g[0] = t.sp + 24#64) live.nested access 64 203 "

    def test_frame_consumes_reached_state(self):
        proof = _ready(self.child, 7, self.decl)
        self.assertIn("world.memory.walk world.sep st.1", proof)
        self.assertIn("childRoot.carry st.1", proof)
        self.assertIn("pcAt base 8", proof)
        self.assertIn("slices ((live.stack access).carry st.1) 24", proof)

    def test_wrong_depth(self):
        self.child.depth = 48
        with self.assertRaises(ValueError):
            _ready(self.child, 7, self.decl)

    def test_no_argument(self):
        with self.assertRaises(ValueError):
            _ready(self.child, 7, "live.nested access 64 203 ")

    def test_frame_mismatch(self):
        src = "theorem pointCall x\n    (link : x)\n    (fit : k+n ≤ 64)\n    (body : x)\n    (post : x) := by\n  exact resumeView"
        with self.assertRaises(ValueError):
            _point_rule(src, 48)
