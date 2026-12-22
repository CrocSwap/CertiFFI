# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .function_observe import emit_observe
from .function_spec import Buffer, FunctionSpec, Scalar


class ProjectionTests(unittest.TestCase):
    def test_independent_anchors(self):
        spec = FunctionSpec("ct_example", (), 0, ("w0",))
        text = emit_observe(SimpleNamespace(spec=spec, depth=32))
        self.assertIn("atSnap s₀ v s", text)
        self.assertIn("v.sp = a.stack + 32#64", text)
        self.assertIn("atSnap s₀ v t", text)
        self.assertIn("⟨run.walk,last.2⟩", text)
        self.assertIn("Observed t (results v)", text)

    def test_guarded_pointer_and_register_width(self):
        spec = FunctionSpec("ct_example", (
            Buffer("dst", 0, 65, "w", 1),
            Buffer("src", 1, "n", "r", 1, active="flag ≠ 0", capacity=32),
        ), 16, ("dst", "x0"), scalars=(Scalar("flag", 2, 32), Scalar("n", 3, 32, "n ≤ 32")))
        text = emit_observe(SimpleNamespace(spec=spec, depth=16))
        self.assertIn("(a.x2.toNat ≠ 0) → 0 < (a.x3.toNat) → v.g[1] = a.p1", text)
        self.assertIn("v.g[2].extractLsb' 0 32 = a.x2", text)
        self.assertIn("domain3 : a.x3.toNat ≤ 32", text)
        self.assertIn("Observed a t (results a v)", text)
