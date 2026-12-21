/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Scrub
open CertiFFI.Programs.Signer.Function.CTKernel.Gen.CtEcdsaSignEnvelopeBlocks
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

variable (base : BitVec 64) (g : Vector (BitVec 64) 31) (sp : BitVec 64)
    (fl : Option (BitVec 4)) (dit ssbs : BitVec 1) (V : Bytes) (d lo hi : BitVec 64)

private theorem zeroOrr (rd : BitVec 5) (r : ArmFull.Regs) :
    (LogicalShift.result .LogicalOp_ORR false
      (LogicalShift.Orr.operands ⟨1, 0, 31, 0, 31, rd⟩) r).1 = 0#64 := by
  change (0#64 ||| (0#64 <<< (0 : Nat))) = _
  decide +kernel

private theorem destOrr (rd : BitVec 5) :
    (LogicalShift.Orr.operands ⟨1, 0, 31, 0, 31, rd⟩).Rd = rd := rfl

private theorem ifZero (p : Prop) [Decidable p] (x y : BitVec 64) :
    (if p then x else y) = 0#64 ↔ (p → x = 0#64) ∧ (¬ p → y = 0#64) := by
  by_cases h : p <;> simp [h]

theorem cleared (i : Fin 31) (h : 1 ≤ i.val ∧ i.val ≤ 18) :
    (block3_out base g sp fl dit ssbs V d lo hi).g[i] = 0#64 := by
  change (block3_out base g sp fl dit ssbs V d lo hi).g[i.val] = _
  simp only [block3_out, b3_g_40, b3_g_37, b3_g_34, b3_g_33, b3_g_32,
    b3_g_31, b3_g_30, b3_g_29, b3_g_28, b3_g_27, b3_g_26, b3_g_25, b3_g_24,
    b3_g_23, b3_g_22, b3_g_21, b3_g_20, b3_g_19, b3_g_18, b3_g_17, b3_g_16,
    zeroOrr, destOrr, Vector.getElem_setIfInBounds]
  have h31 : 31 ≠ i.val := by omega
  have h30 : 30 ≠ i.val := by omega
  have h29 : 29 ≠ i.val := by omega
  simp [h31, h30, h29, ifZero]
  <;> omega

def Scrubbed (t : State) : Prop :=
  ∀ i : Fin 31, 1 ≤ i.val ∧ i.val ≤ 18 → t.regs.gpr[i] = 0#64

theorem scrubOfSnap {a t : State}
    (h : atSysSnap a (block3_out base g sp fl dit ssbs V d lo hi) t) : Scrubbed t := by
  intro i hi'
  rw [h.1.2.1]
  exact cleared base g sp fl dit ssbs V d lo hi i hi'

theorem epilogue {E : Env} (good : E.Safe) (det : CodeDet E.code) (a : State)
    (code : CodeAt E base) (ok : Block3Ok E a base g sp fl dit ssbs V d lo hi) :
    Region.SysContract E (pcAt base 14) (pcAt base 40) (atSysState a g sp fl dit ssbs V)
      (fun t => atSysSnap a (block3_out base g sp fl dit ssbs V d lo hi) t ∧ Scrubbed t) := by
  intro s hat st
  obtain ⟨n, t, r, atRet, snap⟩ :=
    block3 E good det a base g sp fl dit ssbs V d lo hi code ok s hat st
  exact ⟨n, t, r, atRet, snap, scrubOfSnap base g sp fl dit ssbs V d lo hi snap⟩

theorem scratchEq {s t : State} (hs : Scrubbed s) (ht : Scrubbed t)
    (i : Fin 31) (range : 1 ≤ i.val ∧ i.val ≤ 18) : s.regs.gpr[i] = t.regs.gpr[i] :=
  (hs i range).trans (ht i range).symm


/-- Keep the return status, LR and any other non-scratch labels unchanged.
Only the caller-saved range is released by the epilogue. -/
def beforeClear (exitMask : Nat → Bool) (i : Nat) : Bool :=
  exitMask i || (1 ≤ i && i ≤ 18)

theorem recover (exitMask : Nat → Bool) (holds : State → Prop)
    (post : ∀ s, holds s → Scrubbed s) (i : Fin 31)
    (mid : beforeClear exitMask i.val = true) (pub : exitMask i.val = false)
    (s t : State) (hs : holds s) (ht : holds t) :
    s.regs.gpr[i] = t.regs.gpr[i] := by
  apply scratchEq (post s hs) (post t ht)
  simpa [beforeClear, pub] using mid

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0Scrub
end
