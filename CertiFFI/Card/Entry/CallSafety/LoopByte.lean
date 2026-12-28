/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.LoopEnd
public import CertiFFI.Card.Entry.CallSafety.ByteAccess

/-! A word subtraction of zero-extended byte loads gives both the difference
and the mismatch test. Keep the value and flags tied to the same instruction. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Entry.CallSafety.Loop
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Release.Export
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false

def loadByte (a : BitVec 8) := LdstKit.loadVal 8 32 false a

theorem lowByteLoad (a : BitVec 8) : WordResult.low (loadByte a) = a.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  change (LdstKit.loadVal 8 32 false a).toNat % 2^32 = _
  rw [IsaWitness.Release.Export.KitLoad.loadVal_w_zx (by decide), BitVec.toNat_setWidth]

theorem byteDifference (g : Vector (BitVec 64) 31) (rn rm rd : BitVec 5)
    (hn : rn.toNat < 31) (hm : rm.toNat < 31) (a b : BitVec 8)
    (left : g[rn.toNat] = loadByte a) (right : g[rm.toNat] = loadByte b) :
    let res := AddSubShift.result true true ⟨0,0,rm,0,rn,rd⟩ (IsaWitness.Release.Export.KitL1.onGpr g)
    WordResult.low res.1 = a.setWidth 32 - b.setWidth 32 ∧
    condHolds 1#4 res.2 = decide (a ≠ b) := by
  have l := (WordResult.read g rn hn).trans ((congrArg WordResult.low left).trans (lowByteLoad a))
  have r := (WordResult.read g rm hm).trans ((congrArg WordResult.low right).trans (lowByteLoad b))
  constructor
  · change WordResult.low ((ArmFull.Functions.AddWithCarry (IsaWitness.Release.Export.KitL1.rd32G rn g)
      (AddSubImm.opnd2 true (IsaWitness.Release.Export.KitL1.rd32G rm g <<< (0 : Nat))) (AddSubImm.cin true)).1.setWidth 64) = _
    rw [WordResult.low_widen, IsaWitness.Release.Export.KitL1.awc_sub32, BitVec.shiftLeft_zero, l, r]
  · have test := neFlag (IsaWitness.Release.Export.Walk.Counter.sub32 (IsaWitness.Release.Export.KitL1.rd32G rn g) (IsaWitness.Release.Export.KitL1.rd32G rm g <<< (0 : Nat)))
    refine test.trans ?_
    rw [BitVec.shiftLeft_zero, l, r]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq, ne_eq,
      ← BitVec.toNat_inj, BitVec.toNat_setWidth]
    have := a.isLt
    have := b.isLt
    omega

end CertiFFI.Card.Entry.CallSafety.Loop
end
