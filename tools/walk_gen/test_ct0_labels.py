# SPDX-License-Identifier: Apache-2.0
"""CT0 scope generation from the joint ABI."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from walk_gen.ct0_labels import Label, Labels
from walk_gen.function_spec import Buffer, FunctionSpec


class TestLabels(unittest.TestCase):
    spec = FunctionSpec("f", (
        Buffer("dst", 0, 65, "w", 1),
        Buffer("src", 1, "n", "r", 1, active="present"),
        Buffer("unused", 2, 0, "rw", 1),
        Buffer("table", None, 32, "r", 8, base="tableBase"),
    ), 32, ("dst",), aliases=(("src", "dst"),))
    mapping = {("f", "src"): Label(True, True), ("f", "dst"): Label(False, True),
               ("f", "unused"): Label(True, True), ("f", "table"): Label(False, False)}

    def render(self, phase, **changes):
        values = {**self.mapping, **{("f", k): v for k, v in changes.items()}}
        labels = Labels.bind(self.spec, values, public_suffix=32)
        return labels.render(phase, depth=4128, sp="sp0", base=lambda b: b.base or b.name)

    def test_footprint(self):
        entry = self.render("entry")
        self.assertNotIn("(dst)", entry)
        self.assertIn("(present)", entry)
        self.assertIn("(n : Nat)", entry)
        self.assertNotIn("unused", entry)
        self.assertIn("i < 4096", entry)
        self.assertIn("- 4128#64", entry)
        self.assertIn("(dst)", self.render("exit"))
        self.assertNotIn("(src)", self.render("writes"))
        self.assertIn("(tableBase)", self.render("entry", table=Label(True, True)))

    def test_alias(self):
        both = self.render("entry", dst=Label(True, True))
        self.assertIn("(dst)", both)
        self.assertIn("(src)", both)
        self.assertIn(" ∨ ", both)

    def test_fail_closed(self):
        for bad in ({}, {**self.mapping, ("f", "typo"): Label(False, False)}):
            with self.assertRaises(ValueError):
                Labels.bind(self.spec, bad)
        with self.assertRaises(ValueError):
            Label(1, False)
        with self.assertRaises(ValueError):
            Labels.bind(self.spec, self.mapping, public_suffix=33)
        with self.assertRaises(ValueError):
            self.render("unknown")

    def test_capture(self):
        lab = Labels.bind(self.spec, self.mapping)
        code = lab.render("exit", depth=32, sp="q", base=lambda _: "i")
        self.assertIn("fun (q' :", code)
        self.assertIn("∃ i' <", code)
        self.assertIn("= (i) +", code)

    def test_empty(self):
        lab = Labels.bind(FunctionSpec("g", (), 0, ("w0",)), self.mapping)
        self.assertTrue(lab.render("entry", depth=0, sp="sp", base=str).endswith("False"))
