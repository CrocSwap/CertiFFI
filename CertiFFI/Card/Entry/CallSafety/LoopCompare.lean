/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Walk.WordResult

/-! Compare unshifted W registers without requiring zero upper halves. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

theorem cmpZeroW (g : Vector (BitVec 64) 31) (rm rn : BitVec 5)
    (hm : rm.toNat < 31) (hn : rn.toNat < 31) :
    Sail.BitVec.extractLsb
      (AddSubShift.result true true ⟨0,0,rm,0,rn,31⟩ (IsaWitness.Release.Export.KitL1.onGpr g)).2 2 2 =
      BitVec.ofBool (WordResult.low g[rn.toNat] == WordResult.low g[rm.toNat]) := by
  change Sail.BitVec.extractLsb (ArmFull.Functions.AddWithCarry
    (IsaWitness.Release.Export.KitL1.rd32G rn g) (~~~(IsaWitness.Release.Export.KitL1.rd32G rm g <<< (0 : Nat))) 1#1).2 2 2 = _
  rw [BitVec.shiftLeft_zero, IsaWitness.Release.Export.Walk.Counter.sub32, WordResult.read g rn hn, WordResult.read g rm hm]

end CertiFFI.Card.Entry.CallSafety.Loop
end
