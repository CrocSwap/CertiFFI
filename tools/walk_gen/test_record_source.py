# SPDX-License-Identifier: Apache-2.0
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace

from .record_caller import emit_caller, tracked
from .record_compose import composition
from .record_source import lift, _blocks


class SourceTests(unittest.TestCase):
    def test_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            (root / "A.lean").write_text("ok")
            self.assertEqual(tracked(root, ["A"]), {"A": "ok"})
            (root / "B.lean").symlink_to(root / "A.lean")
            for invalid in [["B"], [".."], ["A", "A"], ["X"]]:
                with self.assertRaises(ValueError):
                    tracked(root, invalid)

    def test_nested_edge(self):
        call = "(block6_taken E (by exact (a b)) ?_) post"
        self.assertEqual(_blocks(call, "ctx.scope", lambda k: f" view{k}"),
                         "(Scope.block6_taken E (by exact (a b)) ?_ ctx.scope view6) post")
        for invalid in ["block0 E", "(block1 E (x)"]:
            with self.assertRaises(ValueError):
                _blocks(invalid, "ctx", lambda _: "")

    def test_declarations(self):
        s = """@[expose] public noncomputable section
namespace Example
theorem unused : True := trivial
theorem returns (im : Image E base) :
    Contract E pc next pre post :=
  (returnThroughLR im.good im.det ret resume low lr done)
end Example
end
"""
        proof = composition("Parent", [s], "Child", "invoke", "", {}, {}, {}, {}, 13)
        self.assertIn("RecordedContract.returnThroughLR im.good im.det (ctx.scope.rows 13", proof)
        self.assertNotIn("unused", proof)
        with self.assertRaisesRegex(ValueError, "call bindings"):
            composition("Parent", [s], "Child", "invoke", "", {2: ""}, {}, {}, {}, 13)
        for invalid in [s.replace(" E pc", " F pc"), s.replace("resume", "-- resume")]:
            with self.assertRaises(ValueError):
                lift("Parent", invalid, lambda _, d: d)

    def test_child_inventory(self):
        p = SimpleNamespace(spec=SimpleNamespace(frame=16), depth=32,
                            returns=(9,), calls=((2, "child"),))
        for name, site in [("wrong", 2), ("child", 1)]:
            with self.assertRaisesRegex(ValueError, "unexpected recorded child"):
                emit_caller(p, SimpleNamespace(calls={site: ""}, child=name))
