/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.TwoRunLdpScope
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarStoreFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts

/-! Sufficient machine and translation facts for scalar stack and post-index accesses. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitStore KitStoreExact KitTwoRunStep
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady ReadReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.modelFacts_Add_PairReads



variable {pub : Nat → Prop} {va : BitVec 64} {s : State} {len : Nat}

theorem start_regs (x : Op) (s : State) :
    (start x s).regs = Register.SEE.set x.form.seeIndex s.regs :=
  (KitScalarExact.regs _ _ _ _).trans (KitTwoRunStep.skipState_regs _ _)

theorem start_mem (x : Op) (s : State) : (start x s).mem = s.mem := by
  unfold start KitScalarExact.start KitScalarExact.front seen
  simp only [skipState_mem]

namespace Read
open ReadReadyViewTc

structure Facts (pub : Nat → Prop) (va : BitVec 64) (len : Nat) (s : State) : Prop where
  scope : LdpScope pub 0 s
  backed : DataMemoryBacked s
  low : va.toNat + len ≤ 2 ^ 55
  byte : (el0ReadByte? s va).isSome
  size : len = 1 ∨ len = 4 ∨ len = 8
  align : isAligned va len = true

theorem Facts.starting (x : Op) (h : Facts pub va len s) : Facts pub va len (start x s) := by
  have a := ldpScope_see x.form.seeIndex h.scope
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := start_regs x s
  have m : (start x s).mem = viewed.mem := start_mem x s
  have w := ViewKeep.viewKeep_sameRegs (s := {s with regs := Register.SEE.set x.form.seeIndex s.regs}) r m
  refine ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user)
    (dataMemoryBacked_seeSet _ h.backed), h.low, ?_, h.size, h.align⟩
  rw [w.readByte,(ViewKeep.viewKeep_seeSet s x.form.seeIndex).readByte]
  exact h.byte

theorem Facts.access (h : Facts pub va len s) (tag : Bool) (D : AccessDescriptor) :
    ScalarLoad.Backed s va len
      (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false tag D s.regs) := by
  obtain ⟨c,pa,u,cfg,_,hit,_⟩ := readAt_of_view (al := true) h.byte (by simp)
  obtain ⟨_,I⟩ := inScope_of_ldpScope h.scope D
  have i := inScope_of_view h.backed
    (accScope_accGPR0T tag D s.regs h.scope.2.1.1 h.scope.2.1.2)
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) (dataLoadAcc_accGPR0T tag D s.regs)
    cfg h.low 0 (by have := h.size; omega)
  have off : va.toNat % 4096 + len ≤ 4096 := by
    have al := h.align
    simp only [isAligned,beq_iff_eq] at al
    rcases h.size with rfl|rfl|rfl <;> omega
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u hit
  refine ⟨c,by simp at i; exact i,?_⟩
  intro alt ha
  change alt ∈ (translate c (memOf s) ⟨false,true,false,true⟩ va).alts at ha
  have ha' := ha
  rw [single,List.mem_singleton] at ha
  subst alt
  exact ⟨_,_,_,_,rfl,TwoRunLdpScope.quantity_backed h.backed cfg rfl off _ ha' pa _ _ _ rfl⟩

theorem Facts.ready {x : Op} (h : Facts pub (addr x s) (n x) s)
    (a : Ready x s) : Prepared x s := by
  refine ⟨a,h.size.imp_right (fun e => Or.inr e),?_⟩
  intro D
  have w := (h.starting x).access (tc x) D
  rw [show (start x s).regs = (seen x s).regs from KitScalarExact.regs _ _ _ _] at w
  exact w

end Read

namespace Write
open ScalarStore (Facts)

theorem starting (x : Op) (h : Facts pub va len s) : Facts pub va len (start x s) := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := start_regs x s
  have m : (start x s).mem = viewed.mem := start_mem x s
  have a : LdpScope pub 0 viewed := ldpScope_see _ h.scope
  have b : DataMemoryBacked viewed := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.size, h.align⟩


theorem ready {x : Op} (h : Facts pub (addr x s) (n x) s)
    (a : Ready x s) : Prepared x s := by
  refine ⟨a,?_⟩
  intro D
  have w := (starting x h).write (tc x) D
  rw [show (start x s).regs = (seen x s).regs from KitScalarExact.regs _ _ _ _] at w
  exact w

end Write


end CertiFFI.Card.Rules.Release.TwoRun.ScalarIndex
end
