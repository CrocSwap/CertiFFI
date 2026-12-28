/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.WindowFacts
public import CertiFFI.Card.Entry.FunctionalAdapter

/-! A child result is relative to the actual state before BL. LR is
changed by BL, so the register frame ends at X29. -/
open IsaWitness.Release.Export.Walk.CalleeFrame (retX30Fields)
open IsaWitness.Release.Export.KitMem (InFoot Untagged)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
open CertiFFI.Card.Walk CertiFFI.Card.Walk.OpStep CertiFFI.Card.Walk.Region
open CertiFFI.Card.Entry CertiFFI.Card.Rules.Release.Export KitMem CalleeFrame
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open OSWitness.Machine
set_option autoImplicit false
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts

structure Returns (_E : Env) (P : VA → Prop) (dst stack : VA) (depth : Nat) (s t : State) : Prop where
  mem : Mapped P t
  sp : t.regs.SP_EL0 = s.regs.SP_EL0
  callee : ∀ i (hi : i < 30), 19 ≤ i → t.regs.gpr[i]'(by omega) = s.regs.gpr[i]'(by omega)
  frame : ∀ q, Untagged q → ¬ InFoot dst 32 q → ¬ InFoot stack depth q →
    el0ReadByte? t q = el0ReadByte? s q

variable {P : VA → Prop} {E : Env} {u v t b : State} {d p : VA} {n : Nat}

/-- A scratch result inside the frame leaves every byte outside the frame unchanged. -/
theorem Returns.stackFrame (h : Returns E P p p n u t) (size : 32 ≤ n := by decide) :
    ∀ q, Untagged q → ¬ InFoot p n q → el0ReadByte? t q = el0ReadByte? u q := by
  intro q low away
  exact h.frame q low (fun ⟨j,hj,eq⟩ => away ⟨j,Nat.lt_of_lt_of_le hj size,eq⟩) away

theorem Returns.ofRet {imm : BitVec 26}
    (bl : BlPost u v imm) (ret : RetPost b t retX30Fields) (last : Run E 1 b t)
    (mapped : Mapped P b) (sp : b.regs.SP_EL0 = v.regs.SP_EL0)
    (regs : ∀ i (hi : i < 31), 19 ≤ i → b.regs.gpr[i] = v.regs.gpr[i])
    (frame : ∀ q, Untagged q → ¬ InFoot d 32 q → ¬ InFoot p n q →
      el0ReadByte? b q = el0ReadByte? v q) : Returns E P d p n u t := by
  refine ⟨⟨fun q h => last.walk.normal (mapped.normal q h),mapped.low,?_⟩,
    ret.sp.trans (sp.trans bl.sp),?_,?_⟩
  · intro q h
    rw [IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,ret.frame]
    exact mapped.present q h
  · intro i hi ge
    rw [ret.gpr,regs i (by omega) ge,bl.gpr,Vector.getElem_set_ne (by omega)] <;> omega
  · intro q low dst stk
    rw [ret.frame,IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset,frame q low dst stk,bl.frame,
      IsaWitness.Release.Export.SeeResetView.el0ReadByte?_seeReset]

/-- Keep the exact length of a body ending at RET while attaching its functional
post. The recorded endpoint is fixed before invoking the general adapter. -/
theorem fieldReturnAt {plan : AccessPlan} {entry pc lr : VA} {imm : BitVec 26}
    {align m : Nat} {A Q : State → Prop}
    (k : OSWitness.Linux.LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (site : RetSite E pc lr) (first : entry ≠ lr) (exit : pc ≠ lr)
    (row : plan pc = some (.ret retX30Fields,align))
    (bl : BlPost u v imm) (start : At E entry v)
    (walk : ∃ b, Run E m v b ∧ At E pc b ∧ (Mapped P b ∧ b.regs.gpr[30] = lr) ∧
      Recorded (omitPC plan pc) E P m v b)
    (body : Contract (stopAt E lr) entry pc A Q) (input : A v)
    (sp : ∀ b, Q b → b.regs.SP_EL0 = v.regs.SP_EL0)
    (regs : ∀ b, Q b → ∀ i (hi : i < 31), 19 ≤ i → b.regs.gpr[i] = v.regs.gpr[i])
    (frame : ∀ b, Q b → ∀ q, Untagged q → ¬ InFoot d 32 q → ¬ InFoot p n q →
      el0ReadByte? b q = el0ReadByte? v q) :
    ∃ b t, Run E m v b ∧ At E pc b ∧ Q b ∧ Run E 1 b t ∧ At E lr t ∧
      Returns E P d p n u t ∧ Recorded plan E P (m+1) v t := by
  obtain ⟨b,run,cur,⟨mem,link⟩,log⟩ := walk
  have one : RecordedContract (omitPC plan pc) E P entry pc (fun s => s = v) (fun s => s = b) := by
    rintro _ _ rfl
    exact ⟨m,b,run,cur,rfl,log⟩
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det site.mem
    first exit site.low one (by rintro _ rfl; exact input) (by rintro _ rfl; exact link)
  obtain ⟨_,_,_,_,⟨eq,post⟩,_⟩ := both v start rfl
  have q : Q b := eq ▸ post
  obtain ⟨t,last,out,rp,tail⟩ := Recorded.stepRet (P := P) good det site cur link row
  refine ⟨b,t,run,cur,q,last,out,Returns.ofRet bl rp last mem (sp b q) (regs b q) (frame b q),
    Recorded.append (log.extend ?_) tail⟩
  intro a r hit
  unfold omitPC at hit
  split at hit
  · contradiction
  exact hit

/-- Keep the functional state just before RET and the actual return to the
caller in one record, for a four-limb result and arbitrary scratch depth. -/
theorem fieldReturn {plan : AccessPlan} {entry pc lr : VA} {imm : BitVec 26}
    {align : Nat} {A Q R : State → Prop}
    (k : OSWitness.Linux.LinuxK) (good : E.Safe) (det : CodeDet E.code)
    (site : RetSite E pc lr) (first : entry ≠ lr) (exit : pc ≠ lr)
    (row : plan pc = some (.ret retX30Fields,align))
    (bl : BlPost u v imm) (start : At E entry v)
    (walk : RecordedContract (omitPC plan pc) E P entry pc R
      (fun t => Mapped P t ∧ t.regs.gpr[30] = lr))
    (ready : R v) (body : Contract (stopAt E lr) entry pc A Q) (input : A v)
    (sp : ∀ b, Q b → b.regs.SP_EL0 = v.regs.SP_EL0)
    (regs : ∀ b, Q b → ∀ i (hi : i < 31), 19 ≤ i → b.regs.gpr[i] = v.regs.gpr[i])
    (frame : ∀ b, Q b → ∀ q, Untagged q → ¬ InFoot d 32 q → ¬ InFoot p n q →
      el0ReadByte? b q = el0ReadByte? v q) :
    ∃ m b t, Run E m v b ∧ At E pc b ∧ Q b ∧ Run E 1 b t ∧ At E lr t ∧
      Returns E P d p n u t ∧ Recorded plan E P (m+1) v t := by
  have one : RecordedContract (omitPC plan pc) E P entry pc (fun s => s = v)
      (fun t => Mapped P t ∧ t.regs.gpr[30] = lr) :=
    RecordedContract.conseq (by rintro _ rfl; exact ready) walk (fun _ h => h)
  have both := Attach.beforeRet (plan := plan) (attachContract body) k good det site.mem
    first exit site.low one (by rintro _ rfl; exact input) (fun _ h => h.2)
  obtain ⟨m,b,run,cur,⟨⟨mem,link⟩,post⟩,log⟩ := both v start rfl
  obtain ⟨t,last,out,rp,tail⟩ := Recorded.stepRet (P := P) good det site cur link row
  exact ⟨m,b,t,run,cur,post,last,out,
    Returns.ofRet bl rp last mem (sp b post) (regs b post) (frame b post),log.append tail⟩

end CertiFFI.Programs.Signer.Function.Card.CTKernel.Standalone
end
