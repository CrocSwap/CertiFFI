# SPDX-License-Identifier: Apache-2.0
import unittest
from dataclasses import replace
from types import SimpleNamespace

from ..compose_cases import listing, fold
from .compose import compose
from .loop_join import Arm, Impossible, Split, emit, select, Unsupported
from .loop_paths import paths
from .test_loop_paths import code, op, ret


class JoinTests(unittest.TestCase):
    def setUp(self):
        self.p = compose(listing(*fold()))

    def test_real_arguments(self):
        seen = []
        def choose(kind, i):
            n = next(j for j, p in enumerate(self.p.paths) if p.kind == kind)
            def proof(lemma, args):
                seen.append((i, lemma, args))
                return f"exact {lemma}"
            return Arm(n, proof)
        j = emit(self.p, "inv", "xs.length", choose, "Q")
        self.assertEqual(j.cost, "Loop.returnCost 4 3 (fun _ => 4) (fun _ => 5) (xs.length)")
        self.assertEqual(seen, [
            ("0", "path0.finish", ("guard2",)), ("0", "path1.body", ("guard2",)),
            ("i", "path2.body", ("d3", "span3", "perm3", "guard6")),
            ("i", "path3.finish", ("d3", "span3", "perm3", "guard6"))])
        self.assertIn("site (img) 3", j.proof)
        self.assertEqual(j.proof.count("intro i hi"), 2)

    def test_split_early_exit(self):
        rows = code(("cbz", 1, 5, 0), op, ("cbnz", 0, 4, 1), op,
                    ("condBranch", (1 << 19)-3, 1), op, ret)
        sk = SimpleNamespace(head=1)
        p = replace(self.p, skeleton=sk, paths=paths(rows, sk))
        choice = Split("hit i", Arm(2, "exact early"), Arm(4, "exact last"))
        j = select(p, "exit", choice)
        self.assertEqual(j.cost, "(if hit i then 3 else 6)")
        self.assertIn("ite_eq_left hsel", j.proof)
        self.assertIn("ite_eq_right hsel", j.proof)
        nested = select(p, "exit", Split("i < n", choice, Impossible("omega")))
        self.assertIn("by_cases hsel_ : hit i", nested.proof)
        self.assertEqual(nested.cost, f"(if i < n then {j.cost} else 0)")

    def test_invalid(self):
        for t in (Arm(-1, "rfl"), Arm(4, "rfl"), Arm(True, "rfl"), Arm(2, "rfl"),
                  Arm(3, ""), Split("a\nb", None, None), None):
            with self.subTest(t=t), self.assertRaises(Unsupported):
                select(self.p, "exit", t)
        with self.assertRaises(Unsupported):
            emit(replace(self.p, skeleton=None), "inv", "n", None, "Q")
