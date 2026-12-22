# SPDX-License-Identifier: Apache-2.0
from dataclasses import replace
from types import SimpleNamespace as NS
import unittest

from .encodings import Row
from .record_snapshot import Snapshot, emit_snapshot


SOURCE = """@[expose] public noncomputable section
namespace Test
open Gen.CtOtherBlocks in
theorem other (h : X) :
    Contract E x y (atSnap s v) Q := by
  exact block0 E h
variable (base : BitVec 64)
private theorem step (h : X) :
    ∃ u, Contract E x y (atSnap s v) (atSnap s u) ∧ R u := by
  exact ⟨_,block0 E h,r⟩
theorem body (c₁ : X) :
    Done E base c := by
  obtain ⟨u,a,h⟩ := step base c₁
  refine Contract.seq (a.seq (child h)) (fromHolds ?_)
  exact establish (t := v) h
theorem Done.wrap (h : Contract E x y (atSnap s t) Q) :\n    Done E base c := by\n  exact h\nend Test
end
"""


class SnapshotTests(unittest.TestCase):
    def setUp(self):
        self.plan = NS(spec=NS(symbol="ct_test",frame=144),blocks=(NS(idx=0,start=0,end=1),))
        self.desc = Snapshot({"Test": SOURCE},external=("child",),aliases={"Done":"c.s₀"},
                             arguments={("body","child"):("grant",)})

    def test_section_anchor(self):
        src = emit_snapshot(self.plan,self.desc)["Snapshot"]
        self.assertNotIn("theorem other",src)
        self.assertNotIn("theorem recorded_Done",src)
        self.assertIn("∃ u, RecordedContract plan E P",src)
        self.assertIn("recorded_step (scope := scope) (world := world) base",src)
        self.assertIn("scope : Scope plan E P c.s₀ base",src)
        self.assertIn("RecordedDone plan E P base c",src)
        self.assertIn("RecordedContract.seq (a.seq (recorded_child scope world grant h))",src)
        self.assertIn("RecordedContract.fromHolds",src)
        self.assertIn("RecordedContract.establish (v := v)",src)

    def test_nested_namespace_opens(self):
        base = "CertiFFI.Programs.Signer.Function.CTKernel"
        src = SOURCE.replace("namespace Test", f"namespace {base}.Test\nopen Helpers (stepX)")
        src = src.replace("end Test", f"end {base}.Test")
        text = emit_snapshot(self.plan,replace(self.desc,sources={"Test":src}))["Snapshot"]
        self.assertIn(f"namespace {base}.Test\nopen Helpers (stepX)",text)
        # Lean resolves the explicit subnamespace open twice if its parent is reopened.
        self.assertFalse(any(base in line.split()[1:] for line in text.splitlines()
                             if line.startswith("open ")))

    def test_identity_edge(self):
        src = SOURCE.replace("block0 E h,r", "Contract.refl E x (atSnap s v),r")
        text = emit_snapshot(self.plan,replace(self.desc,sources={"Test":src}))["Snapshot"]
        self.assertIn("RecordedContract.refl plan E P x (atSnap s v)",text)

    def test_private_helpers(self):
        src = SOURCE.replace("variable (base", """private def spare := 7
private def first := 3
private def second := first
variable (base""").replace("block0 E h,r","block0 E h,second")
        text = emit_snapshot(self.plan,replace(self.desc,sources={"Test":src}))["Snapshot"]
        self.assertNotIn("spare",text)
        self.assertIn("private def first",text)
        self.assertIn("private def second",text)
        self.assertIn("private theorem recorded_step",text)

    def test_pair(self):
        row = Row(0,"ldp",(1,116,9,29,8),"next",(2,))
        spec = replace(self.desc,pairs={0:("t","fp",112,"span")})
        src = emit_snapshot(self.plan,spec,[row])["Snapshot"]
        self.assertIn("t.g[29] - 96#64 = t.sp + 16#64",src)
        with self.assertRaisesRegex(ValueError,"outside"):
            emit_snapshot(self.plan,replace(spec,pairs={0:("t","fp",80,"span")}),[row])

    def test_drift(self):
        with self.assertRaisesRegex(ValueError,"count"):
            emit_snapshot(self.plan,replace(self.desc,arguments={("body","child"):("a","b")}))
        with self.assertRaisesRegex(ValueError,"forward"):
            emit_snapshot(self.plan,replace(self.desc,forward={"(h : A)":["missing"]}))

    def test_named_section_call(self):
        spec = replace(self.desc, named=("step",), binders={"step":"(span : S)"},
                       arguments={**self.desc.arguments, ("body","step"):("(span := win)",)})
        src = emit_snapshot(self.plan,spec)["Snapshot"]
        self.assertIn("recorded_step (scope := scope) (world := world) (span := win) base c₁",src)
