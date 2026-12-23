# SPDX-License-Identifier: Apache-2.0
from walk_gen.program import program
from walk_gen.loop_bindings import Site
from dataclasses import replace
from types import SimpleNamespace
import unittest

from walk_gen.record_flow import BodyBinding, BodyBindings
from .record_body_binding import body_grants, emit_body_binding


SOURCE = f"""@[expose] public noncomputable section
namespace {program().kernel}.Outer.N
open Linked
variable {{c : Call}}
theorem result (m : Machine E) :
    Success E base c := by
  have run := worker m
  exact Contract.conseq pre run post

include hf in
theorem entryResult (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s) :
    Success (imageEnv witnessLayout a witnessImage) base c := by
  exact result hp cl ha hs m

include hf in
theorem pair (ctx : Bytes 200)
    (x : CtSignX witnessLayout a witnessImage F sk msg nd r k s) :
    Bodies (imageEnv witnessLayout a witnessImage) base c :=
  ⟨entryResult hf hs ctx x⟩

end {program().kernel}.Outer.N
end
"""
BODY = BodyBinding("ct_callee", "result", "worker", "entryResult")


class BodyBindingTests(unittest.TestCase):
    def render(self, source=SOURCE, body=BODY, calls=((1, "ct_local"), (3, "ct_callee"))):
        plan = SimpleNamespace(spec=SimpleNamespace(symbol="ct_example"), calls=calls)
        children = SimpleNamespace(owner="Outer", calls={1: object()})
        spec = BodyBindings({"Outer.Result": source}, (body,), "pair")
        sites = tuple(Site(i, c, i+1, None) for i, c in calls if i not in children.calls)
        return emit_body_binding(plan, spec, children, sites)

    def test_projection(self):
        out = self.render()
        self.assertIn("Standalone.CtCalleeSnapshot", out)
        self.assertNotIn("CtLocalSnapshot", out)
        self.assertIn("recorded_worker scope world hsc hb hk hm hsp m", out)
        self.assertIn("RecordedContract.conseq pre run post", out)
        self.assertIn("Gen.CtCalleeRecordedBlocks.Scope.ofIndexed hc grant.stores", out)
        self.assertIn("RecordedSuccess (Indexed.access route)", out)
        self.assertIn("RecordedBodies (Indexed.access route)", out)
        self.assertIn("⟨recorded_entryResult hf hs hc ctx x p⟩", out)
        self.assertEqual(out.count("include hf in"), 2)

    def test_proof_locals_are_not_entry_parameters(self):
        src = SOURCE.replace("variable {c : Call}", "variable {c : Call} {seed : Bytes 32} {v t : Snap}")
        out = self.render(src.replace("  have run", "  intro seed v args\n  have run"))
        pre = out.split("theorem recorded_result")[0]
        self.assertNotIn("{seed :", pre)
        self.assertIn("{t : Snap}", pre)
        self.assertIn("intro seed v args", out)

    def test_grant_order(self):
        out = self.render()
        grants = body_grants(["decode"], ["gen"], ["load"])
        self.assertEqual(list(grants.values()), [["decode"], ["gen"], ["load"], ["load"], ["load"]])
        self.assertIn("\n    ".join(grants), out)
        self.assertIn("rw [BitVec.add_assoc, ← BitVec.ofNat_add]", out)

    def test_reject_binding_drift(self):
        for change in (dict(calls=()), dict(calls=((1, "ct_local"), (3, "ct_wrong"))),
                       dict(calls=((1, "ct_local"), (3, "ct_callee"), (3, "ct_callee"))),
                       dict(body=replace(BODY, entry="invalid.entry")),
                       dict(body=replace(BODY, projection="wrong")),
                       dict(body=replace(BODY, worker="missing")),
                       dict(source=SOURCE.replace("worker m", "worker m worker m")),
                       dict(source=SOURCE.replace("nd r k s", "nd s")),
                       dict(source=SOURCE.replace("theorem result ", "theorem result x\ntheorem result ")),
                       dict(source=SOURCE.replace("entryResult hf", "changed hf"))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.render(**change)
