# SPDX-License-Identifier: Apache-2.0
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from ..compose_cases import listing

from . import matrix, value_loop


SOURCE = """layout Demo from image using AAPCS64
def result (_ : List U32) (_ : U32) : BitVec 64 := 0
certify Demo.f (xs : roArray U32 @ x0 length x1) (k : U32 @ x2)
  returns x0 frame 0 keeps abi
  loop (lo hi) invariant (lo ≤ hi ∧ hi ≤ xs.length) decreases (hi - lo)
  models result
"""


class ValueHeader(unittest.TestCase):
    def test_values(self):
        layout, functions = value_loop.interfaces(SOURCE)
        a = functions["f"]
        self.assertEqual(layout, "Demo")
        self.assertEqual((a.values, a.measure), (("lo", "hi"), "hi - lo"))
        self.assertEqual(matrix.declared_shape(a), ["ValueShape.mk", ["list", "Arg",
            ["Arg.ro", 32, 0, ["Bound.length", 1]], ["Arg.scalar", 32, 2]], 0, 0])
        self.assertIn(SOURCE, matrix.author(SOURCE, "Test", 1)[0])
        proof = SOURCE + "    by simp [result]\n"
        self.assertTrue(matrix.author(proof, "Test", 2)[0].endswith(proof))
        self.assertIsNone(matrix.form("-- keeps abi loop (i)\n"))

    def test_scalar(self):
        text = SOURCE.replace("(xs : roArray U32 @ x0 length x1)", "(x : U @ x5)")
        text = text.replace("xs.length", "(x.toNat / 2)").replace("hi - lo", "hi /- ) -/ - lo")
        a = value_loop.interfaces(text)[1]["f"]
        self.assertEqual(a.arguments, (("x", 64, 5, None), ("k", 32, 2, None)))
        self.assertIn("(x.toNat / 2)", a.invariant)

    def test_invalid(self):
        for old, new in (("lo hi", "lo lo"), ("lo hi", "xs hi"), ("lo hi", ""),
                         ("length", "endAt"), ("x2", "x1"), ("x2", "x8"),
                         ("hi - lo", ""), ("decreases", "assumes"),
                         ("models", "assuming sorted models"), ("frame 0", "frame 1")):
            with self.subTest(new=new), self.assertRaises(ValueError):
                matrix.author(SOURCE.replace(old, new, 1), "Test", 1)

    def test_witness_inventory(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "Author.lean"
            path.write_text(SOURCE)
            rows = listing(("movz", 1, 0, 0, 0), ("cbz", 1, 4, 1),
                           ("addImm", 1, 0, 0, 1, 0), ("subImm", 1, 1, 1, 1, 0),
                           ("jump", -3), ("ret", 30))
            fn = matrix.linked.Function("f", 0x1000, tuple(r.word for r in rows),
                                        tuple(rows), (1,) * len(rows))
            with patch.object(matrix.linked, "load_image", return_value={"f": fn}):
                source = matrix.author(path.read_text(), "Test", 1)[0]
                modules = matrix.certification.generate(None, source, "Test", author_module="Test.Author")
                report = dict(sources={})
                with patch.object(matrix, "record_command", side_effect=RuntimeError("stop at tools")):
                    matrix.run_case(None, path, 1, Path(tmp), "Test", Path(tmp) / "render",
                                    report)
            proof = modules["Cases"]
            self.assertIn("model [7] 7", proof)
            self.assertIn("model [7] 8", proof)
            self.assertIn("model [] 7", proof)
            self.assertEqual(modules["Witnesses"].count(".witnessed :"), 3)
            self.assertIn("9223372036854775815", proof)
            self.assertIn("∃ n dst, Run machine n", proof)
            self.assertIn("Recorded accessPlan machine", proof)
            self.assertNotIn("decreases", proof)
            self.assertEqual(report["status"], "command_failed")
            text = matrix.summary(report)
            self.assertIn("loop (lo, hi) initially (0, xs.length)", text)
            # The refusal comes first, the loop behind it.
            self.assertTrue(text.startswith(matrix._summary(report)))
            self.assertTrue(text.endswith("\n\nCandidate value loop (unproved)\n" + report["preview"]))
            self.assertIn("continue with ((lo + 1), (hi - 1))", report["preview"])
            self.assertEqual(report["stage"], "toolchain")


class Diagnostics(unittest.TestCase):
    def setUp(self):
        self.header = value_loop.interfaces(SOURCE)[1]["f"]
        self.plan = value_loop.Preview(("0", "xs.length"), (
            value_loop.Edge("left", "lo < hi ∧ xs[m] < k", ("m + 1", "hi")),
            value_loop.Edge("right", "lo < hi ∧ k ≤ xs[m]", ("lo", "m")),
            value_loop.Edge("empty", "hi ≤ lo", "lo")),
            (value_loop.Edge("skip", "xs.length = 0", "0"),),
            ("m = lo + (hi - lo) / 2",))

    def test_simultaneous(self):
        text = self.plan.render(self.header, "result", ["preserve.right", "decrease.right"])
        self.assertIn("loop (lo, hi) initially (0, xs.length)", text)
        self.assertIn("continue with (m + 1, hi)", text)
        self.assertIn("preserve.right  I(lo, hi), lo < hi ∧ k ≤ xs[m] ⊢ I(lo, m)", text)
        self.assertIn("rank(lo, m) < rank(lo, hi)", text)
        self.assertNotRegex(text, r"sorted|preserve.left|x[012]|return.skip")

    def test_entry_and_exit(self):
        text = self.plan.render(self.header, "result", ["init", "return.empty", "return.skip"])
        self.assertIn("init  ¬(xs.length = 0) ⊢ I(0, xs.length)", text)
        self.assertIn("return.skip  xs.length = 0 ⊢ 0 = result xs k", text)
        self.assertIn("return.empty  I(lo, hi), hi ≤ lo ⊢ lo = result xs k", text)
        self.assertNotIn("decrease.", text)

    def test_gaps(self):
        with self.assertRaisesRegex(ValueError, "ambiguous binding"):
            value_loop.Preview(("0",), self.plan.edges).render(self.header, "result")
        with self.assertRaisesRegex(ValueError, "unknown value obligation"):
            self.plan.render(self.header, "result", ["decrease.skip"])

    def test_lean_residuals(self):
        detail = ("error: unsolved goals\ncase decrease.right\nlo hi m : Nat\nh : lo ≤ m\n"
                  "⊢ m - lo < hi - lo\ncase finish.empty\nlo : Nat\n⊢ lo = answer xs k\n")
        self.assertEqual(matrix.loop_goals(detail), detail.split("\n", 1)[1].strip())
