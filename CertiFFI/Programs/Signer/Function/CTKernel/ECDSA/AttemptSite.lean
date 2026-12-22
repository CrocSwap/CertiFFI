/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.Site
public import CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.AttemptReach

/-! Stack permissions at the attempt call and at its two EC calls.
The input bytes, table view, and register bindings remain separate. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
open CertiFFI.Card.Entry CertiFFI.Card.Walk.CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle EC
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

variable (v : Site) {sp : BitVec 64}

theorem attemptSite (stack : ByteBudget v.env v.entry (sp - 3808#64) 4096)
    (reg : v.current.regs.SP_EL0 = sp) :
    Holds v (.frame 3808) ∧ Holds v (.window (sp + 4#64) 66) ∧
    Holds v (.window (sp + 72#64) 32) ∧ ¬ Holds v (.aligned (sp + 4#64) 8) := by
  have locals := stack.slice 238 288 (by decide)
  rw [show sp - 3808#64 + BitVec.ofNat 64 (16*238) = sp by bv_omega] at locals
  refine ⟨v.frame stack 0 3808 (by rw [reg]; exact (BitVec.sub_add_cancel _ _).symm)
    (by decide), v.window locals 4 66 (by decide), v.window locals 72 32 (by decide), ?_⟩
  intro bad
  have align := locals.alignBot
  unfold Mem.Store.isAligned at align
  have eq : (sp + 4#64).toNat % 8 = 0 := bad.2
  simp only [beq_iff_eq] at align
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at eq
  omega

/-- Word 32 calls generator multiplication and word 35 converts to affine.
Both have the same stack layout, with 496 bytes reserved by the caller. -/
theorem pointSite (stack : ByteBudget v.env v.entry (sp - 3808#64) 3808)
    (reg : v.current.regs.SP_EL0 = sp - 496#64) :
    let p := sp - 496#64
    Holds v (.frame 1200) ∧ Holds v (.frame 496) ∧
    Holds v (.window (p + 296#64) 32) ∧ Holds v (.window (p + 104#64) 96) ∧
    Holds v (.aligned (p + 104#64) 8) ∧ Holds v (.window (p + 32#64) 72) ∧
    PointSlots v.env v.current p := by
  have gen := v.frame stack 132 1200 (by rw [reg]; bv_omega) (by decide)
  have aff := v.frame stack 176 496 (by rw [reg]; bv_omega) (by decide)
  have b := stack.slice 207 496 (by decide)
  rw [show sp - 3808#64 + BitVec.ofNat 64 (16*207) = sp - 496#64 by bv_omega] at b
  have cur := b.carry v.run.walk
  refine ⟨gen,aff,v.window b 296 32 (by decide),v.window b 104 96 (by decide),
    ⟨by decide,?_⟩,v.window b 32 72 (by decide),?_,?_,(fieldSlot cur 37 (by decide)).1,
    pointSlot (k := 13) (m := 96) cur (by decide),affineOutput cur⟩
  · have al := b.align8_at 13
    unfold Mem.Store.isAligned at al
    exact beq_iff_eq.mp al
  · rw [← reg]; exact gen.2
  · rw [← reg]; exact aff.2

end CertiFFI.Programs.Signer.Function.CTKernel.ECDSA.Inner.A
end
