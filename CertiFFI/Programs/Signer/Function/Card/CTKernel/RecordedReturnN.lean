/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.RecordedReturn
public import CertiFFI.Programs.Signer.Function.CTKernel.EC.BlockGlue

/-! Variable-width child frames relative to the state immediately before BL. -/
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem CalleeFrame
open CertiFFI.Programs.Signer.Function.CTKernel
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

structure ReturnsN (_E : Env) (P : VA → Prop) (dst stack : VA) (size depth : Nat)
    (s t : State) : Prop where
  mem : Mapped P t
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  callee : ∀ i (hi : i < 30), 19 ≤ i → t.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega)
  frame : ∀ q, Untagged q → ¬ InFoot dst size q → ¬ InFoot stack depth q →
    el0ReadByte? t q = el0ReadByte? s q

private theorem rangeFoot {p q : VA} {n : Nat} (h : EC.InRange p n q) : InFoot p n q := by
  obtain ⟨j,hj,rfl⟩ := h
  exact ⟨j,hj,rfl⟩

theorem ReturnsN.ofEC {E : Env} {P : VA → Prop} {dst stack : VA} {size depth : Nat}
    {u v t : State} {imm : BitVec 26}
    (bl : BlPost u v imm) (mem : Mapped P t)
    (sp : v.regs.SP_EL0 = stack + BitVec.ofNat 64 depth)
    (saved : EC.CalleeSavedEq v t)
    (frame : EC.MemAgreeOn (fun q => Untagged q ∧ ¬ EC.InRange dst size q ∧
      ¬ EC.InStackScratch v.regs.SP_EL0 depth q) v t) :
    ReturnsN E P dst stack size depth u t := by
  refine ⟨mem,saved.2.trans bl.sp,?_,?_⟩
  · intro i hi ge
    have eq := saved.1 i ge (by omega)
    rw [EC.gprAt_eq_getElem (i := i) (by omega),EC.gprAt_eq_getElem (i := i) (by omega)] at eq
    rw [eq,bl.gpr,Vector.getElem_set_ne (by omega)] <;> omega
  · intro q low out stk
    have outside : ¬ EC.InStackScratch v.regs.SP_EL0 depth q := by
      rw [EC.InStackScratch,sp,BitVec.add_sub_cancel]
      exact fun h => stk (rangeFoot h)
    rw [frame q ⟨low,fun h => out (rangeFoot h),outside⟩,bl.frame,
      IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
