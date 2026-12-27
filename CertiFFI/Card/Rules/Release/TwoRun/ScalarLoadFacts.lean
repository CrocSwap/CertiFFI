/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a 64-bit unsigned-offset load. -/
open IsaWitness.Release.Export.ReadReadyView (readAt_of_view)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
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
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads


structure Facts (pub : Nat → Prop) (va : BitVec 64) (s : State) : Prop where
  scope : LdpScope pub va s
  read : (el0ReadByte? s va).isSome

variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

theorem Facts.starting (x : Op) (h : Facts pub va s) : Facts pub va (start x s) := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := KitTwoRunStep.skipState_regs _ _
  have m : (start x s).mem = viewed.mem := skipState_mem _ _
  have a : LdpScope pub va viewed := ldpScope_see _ h.scope
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  refine ⟨ldpScope_regs_mem r m a,?_⟩
  rw [w.readByte,v.readByte]
  exact h.read

theorem Facts.backed (h : Facts pub va s) (D : AccessDescriptor) :
    Backed s va 8 (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs) := by
  let acc := IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_LOAD false false true D s.regs
  obtain ⟨c,pa,u,cfg,_,hit,_⟩ := readAt_of_view (al := true) h.read (by simp)
  have ok : okResult (translate c (memOf s) (accessOf acc true) va) = some (pa,u) := hit
  obtain ⟨_,_,_,single⟩ := IsaWitness.Std.UserView.okResult_singleton _ pa u ok
  have b := h.scope.2.2.2 D s.regs h.scope.2.1
  change Backed s va 8 acc
  by_cases qty : inQuantity16 va 16
  · obtain ⟨d,I,k⟩ := b.1 qty
    have eq := Option.some.inj (I.cfg.symm.trans cfg)
    subst d
    refine ⟨c,I,?_⟩
    intro alt ha
    specialize k alt ha
    rw [single,List.mem_singleton] at ha
    subst alt
    obtain ⟨ram,bound,back⟩ := k pa _ _ _ rfl
    exact ⟨_,_,_,_,rfl,fun i hi => ram i (by omega),by omega,fun i hi => back i (by omega)⟩
  · obtain ⟨d,_,I,k,_⟩ := b.2 qty
    have eq := Option.some.inj (I.cfg.symm.trans cfg)
    subst d
    refine ⟨c,I,?_⟩
    intro alt ha
    specialize k alt ha
    rw [single,List.mem_singleton] at ha
    subst alt
    exact ⟨_,_,_,_,rfl,k pa _ _ _ rfl⟩

theorem Facts.ready {x : Op} (h : Facts pub (addr x s) s) (size : n x = 8)
    (user : UserReady x.form s) (off : Debug.Off s) (bti : btiFault (seen x s) = false) :
    Ready x s := by
  refine ⟨user,off,bti,by rw [size]; exact h.scope.2.2.1,by simp [size],?_⟩
  intro D
  have w := (h.starting x).backed D
  rw [show (start x s).regs = (seen x s).regs from KitTwoRunStep.skipState_regs _ _] at w
  rw [size]
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
end
