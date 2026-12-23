# SPDX-License-Identifier: Apache-2.0
"""Exercise call proof terms independently of a program's route and namespace."""
from types import SimpleNamespace as Spec
import unittest

from ..program import Program
from .call_projection import equation, fill_steps
from .call_read import emit


class CallProjectionTests(unittest.TestCase):
    def test_patch_order(self):
        self.assertEqual(fill_steps([]), "")
        writes = [(0, None, ("V",), ("(patchA V)",)),
                  (1, None, ("(patchA V)",), ("(patchA V)",)),
                  (2, None, ("(patchA V)",), ("(patchB V)",))]
        proof = fill_steps(writes)
        self.assertIn("unfold patchB patchA", proof)
        self.assertEqual(proof.count("apply Standalone.Filled.patchAt"), 2)
        with self.assertRaisesRegex(ValueError, "missing projection"):
            equation("eq", "lhs", "base", 0, "")

    def test_read_names_and_residue(self):
        program = Program("CertiFFI.Programs.Sample", kernel_module="Core", card_module="Card.Sample")
        caller = Spec(symbol="outer", frame=16, buffers=(), exact=(), aliases=(), disjoint_or_same=())
        child = Spec(symbol="inner", buffers=[
            Spec(reg=0, mode="w", size=32, align=8, active="True"),
            Spec(reg=1, mode="r", size=32, align=1, active="True")])
        row = dict(caller=0, word=9, target=1, depth=0,
                   args=[dict(reg=1, source="root", width=64, stride=0, root=0, off=11)])
        for interior in (True, False):
            text = emit(row, [caller, child], program=program, context="Route.Env", access="policy", interior=interior)
            self.assertIn(f"open {program.kernel} {program.card}", text)
            self.assertIn("(c : Route.Env)", text)
            self.assertIn("policy c", text)
            self.assertIn(".p1.toNat % 8 = 3", text)
            self.assertEqual("To0_9.Reached" in text, interior)
        row["depth"] = 1
        with self.assertRaisesRegex(ValueError, "byte-input leaf"):
            emit(row, [caller, child], program=program, context="Route.Env", access="policy")
