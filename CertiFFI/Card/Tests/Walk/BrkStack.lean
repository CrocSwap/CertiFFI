/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LayoutPlan
public import CertiFFI.Card.Walk.OpStepXzr

@[expose] public noncomputable section
namespace CertiFFI.Card.Tests.Walk.BrkStack
open CertiFFI.Card.Walk CertiFFI.Card.Entry CertiFFI.Card.Entry.CallSafety

def brk (imm : BitVec 16) : Listing.Op := .more (.brk ⟨imm⟩)
def code (imm : BitVec 16) (word : BitVec 32) : Listing.Text :=
  ⟨0, 1, fun _ => word, fun _ => brk imm, fun _ => .trap⟩

theorem full : Layout.rowsOK (code 1 0xd4200020) (fun _ => 1) = true := by decide +kernel
theorem limits : (code 0 0xd4200000).check 0 && (code 65535 0xd43fffe0).check 0 := by decide +kernel
theorem mismatch : (code 1 0xd4200000).check 0 = false := by decide +kernel
theorem noDataStep (imm) : shape (brk imm) = .unsupported := rfl
theorem noEdge (target : Listing.Site) :
    Listing.Site.reaches ⟨code 1 0xd4200020, 0⟩ target = false := by
  simp [Listing.Site.reaches, Listing.Site.outgoing, code, Listing.Flow.map]

theorem discarded (g : Vector (BitVec 64) 31) (v : BitVec 64) : g.setIfInBounds 31 v = g := by
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_setIfInBounds_ne hi (by omega)]

end CertiFFI.Card.Tests.Walk.BrkStack
end

#print axioms CertiFFI.Card.Walk.OpStep.stepLdrUXzrTimed
#print axioms CertiFFI.Card.Walk.OpStep.stepLdpXTimed
