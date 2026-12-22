/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts
public import CertiFFI.Card.Entry.RecordedAgreement

/-! A child result is relative to the actual state before BL. LR is
changed by BL, so the register frame ends at X29. -/
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
set_option autoImplicit false
attribute [local instance] SveV1Closed.step_StepFacts

structure Returns (_E : Env) (P : VA → Prop) (dst stack : VA) (depth : Nat) (s t : State) : Prop where
  mem : Mapped P t
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  callee : ∀ i (hi : i < 30), 19 ≤ i → t.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega)
  frame : ∀ q, Untagged q → ¬ InFoot dst 32 q → ¬ InFoot stack depth q →
    el0ReadByte? t q = el0ReadByte? s q

variable {P : VA → Prop} {E : Env} {u v t b : State} {d p : VA} {n : Nat}

theorem Returns.ofRet {imm : BitVec 26}
    (bl : BlPost u v imm) (ret : RetPost b t retX30Fields) (last : Run E 1 b t)
    (mapped : Mapped P b) (sp : b.regs.SP_EL0 = v.regs.SP_EL0)
    (regs : ∀ i (hi : i < 31), 19 ≤ i → b.regs.gpr[i] = v.regs.gpr[i])
    (frame : ∀ q, Untagged q → ¬ InFoot d 32 q → ¬ InFoot p n q →
      el0ReadByte? b q = el0ReadByte? v q) : Returns E P d p n u t := by
  refine ⟨⟨fun q h => last.walk.normal (mapped.normal q h),mapped.low,?_⟩,
    ret.sp.trans (sp.trans bl.sp),?_,?_⟩
  · intro q h
    rw [SeeResetView.el0ReadByte?_seeReset,ret.frame]
    exact mapped.present q h
  · intro i hi ge
    rw [ret.gpr,regs i (by omega) ge,bl.gpr,Vector.getElem_set_ne (by omega)] <;> omega
  · intro q low dst stk
    rw [ret.frame,SeeResetView.el0ReadByte?_seeReset,frame q low dst stk,bl.frame,
      SeeResetView.el0ReadByte?_seeReset]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
