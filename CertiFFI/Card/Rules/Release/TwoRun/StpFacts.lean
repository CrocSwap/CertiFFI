/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.Export.WriteReadyNormal
public import IsaWitness.Release.Export.TwoRunStpFacts
public import IsaWitness.Release.Export.TwoRunStpWord
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a private signed-offset store. -/
open IsaWitness.Release.Export.KitTwoRunStep (skipState_mem)
open IsaWitness.Release.Export.WriteReadyView (dataStoreAcc_accGPR0)
open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet inScope_of_ldpScope machineScope_of_inScope)
open IsaWitness.Release.TwoRun.StoreFrame (WriteFootprint)
open IsaWitness.Release.TwoRun.StpWord (Facts Ready addr seen start)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StpWord
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStp IsaWitness.Release.Export.KitStpExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
open IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.TwoRun.StoreFrame WriteReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {allow : Nat → Prop}
variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

theorem Facts.starting (x : Fields) (h : Facts pub va s allow) : Facts pub va (start x s) allow := by
  have r : (start x s).regs = (seen s).regs := IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  have m : (start x s).mem = (seen s).mem := skipState_mem _ _
  have a : LdpScope pub va (seen s) := ldpScope_see _ h.scope
  have b : DataMemoryBacked (seen s) := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs r m
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.align⟩

theorem Facts.write (h : Facts pub va s allow) (tag : Bool) (D : AccessDescriptor) :
    WriteReady s va (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tag D s.regs)
      16 true false := by
  obtain ⟨c,I⟩ := inScope_of_ldpScope h.scope D
  have S := IsaWitness.Release.Export.WriteReadyView.accScope_accGPR0 tag D s.regs h.scope.2.1.1 h.scope.2.1.2
  refine writeReady_normal h.backed h.scope.1.memPrem (dataStoreAcc_accGPR0 tag D s.regs) S
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) ?_ h.normal rfl
    (by decide) (by simp) h.low
  intro i hi
  obtain ⟨_,_,e,_⟩ := h.dest i hi
  rw [e]
  rfl

theorem Facts.ready {x : Fields} (h : Facts pub (addr x s) s allow)
    (user : UserReady form s) (off : Debug.Off s) (bti : btiFault (seen s) = false) :
    Ready x s := by
  refine ⟨user,off,bti,h.scope.1.memPrem.lse2,h.align,?_⟩
  intro D
  have w := CertiFFI.Card.Rules.Release.TwoRun.StpWord.Facts.write (Facts.starting x h) (tc x) D
  rw [show (start x s).regs = (seen s).regs from IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _] at w
  exact w

theorem Facts.update {c : Cfg} {pa : Nat} {upd : Option LeafUpdate}
    (h : Facts pub va s allow) (hc : cfgAt s s.regs._PC = some c)
    (ok : okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, upd))
    (sep : IsaWitness.Cycle.Proof.User.Translation.ReadDescDisjoint s) :
    Facts pub va { s with mem := applyUpdate c.ee s.mem upd } allow := by
  have dest : WriteFootprint allow { s with mem := applyUpdate c.ee s.mem upd } va 16 :=
    h.dest.fetch (cfgAt_with_mem s _ ) hc ok rfl
  obtain ⟨alt,mem,eq⟩ : ∃ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      alt.update = upd := by
    unfold okResult at ok
    split at ok
    · rename_i e
      injection ok with ok
      injection ok with _ hu
      exact ⟨_,by rw [e]; exact List.mem_singleton_self _,hu⟩
    cases ok
  subst upd
  have view := ViewKeep.viewKeep_leafUpdate hc mem sep
  exact ⟨ldpScope_applyUpdate hc rfl mem h.scope,
    IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_leafUpdate hc mem
      (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    dest,h.low,fun i hi => view.leaf _ (h.normal i hi),h.align⟩

end CertiFFI.Card.Rules.Release.TwoRun.StpWord
end
