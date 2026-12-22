# SPDX-License-Identifier: Apache-2.0
from types import SimpleNamespace
import unittest

from .record_path import Path, emit_path


def source(body):
    return "@[expose] public noncomputable section\nnamespace Demo\n" + body + "\nend Demo\nend\n"


class PathTests(unittest.TestCase):
    def setUp(self):
        self.plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_test"))
        self.sources = {"Calls": source("def Site (E : Env) := Contract E pc lr A B"),
                        "Loop": source("""theorem walk (good : E.Safe) :
    Contract E pc lr (atSnap s₀ a) B := by
  refine (block5_taken E code) (block5_fall E code)"""),
                        "Wrap": source("""theorem use (im : Image E base) (s : Site E) :
    Contract E pc lr (atSnap s₀ a) B := by
  exact (Demo.walk good x) h.walk s""")}
        self.path = Path(self.sources, ("Site",), {"walk": ("p n 1", ""), "use": ("p n 1", "window")},
                         {5: ("j.val", "7", "h.read")})

    def test_joins(self):
        text = emit_path(self.plan, self.path)["Accept"]
        self.assertIn("Scope.block5_taken E code ctx (window.subspan j.val", text)
        self.assertIn("Scope.block5_fall E code ctx (window.subspan 7", text)
        self.assertIn("Demo.recorded_walk (ctx := ctx) (window := window) good x) h.walk", text)
        self.assertIn("(s : RecordedSite plan E P)", text)

    def test_missing_cursor_edge(self):
        self.sources["Loop"] = self.sources["Loop"].replace("block5_fall", "block6_fall")
        with self.assertRaises(ValueError):
            emit_path(self.plan, self.path)
