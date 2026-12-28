/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunPairIndex
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarIndexFacts
public import IsaWitness.Release.Export.TwoRunStpWord
public import IsaWitness.Release.Export.TwoRunKitStpExact

/-! Exact execution of offset and post-index STP, including the state entering the memory call. -/
open IsaWitness.Release.Export.KitStpExact (before)
open IsaWitness.Release.Export.KitTwoRunStep (skipState_mem)
open IsaWitness.Release.Export.WriteReadyView (dataStoreAcc_accGPR0)
open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet inScope_of_ldpScope machineScope_of_inScope)
open IsaWitness.Release.TwoRun.PairIndex (Ready len start startRegs)
open IsaWitness.Release.TwoRun.ScalarIndex (Op Shape addr base seen tc word)
open IsaWitness.Release.TwoRun.ScalarStore (Facts)
open IsaWitness.Release.TwoRun.StpWord (EventsAt calls)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.PairIndex
open IsaWitness.Release.TwoRun
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitLdpPost IsaWitness.Release.Export.KitStp IsaWitness.Release.Export.KitStpExact IsaWitness.Release.Export.KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore
open IsaWitness.Forms.TwoRun IsaWitness.ModelIface.ModelFacts.Kit.LoadStore
open ScalarIndex (Op Shape seen addr base tc word)
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

open StpWord (EventsAt calls)

open IsaWitness.Release.TwoRun.LdpScope
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open LdpHcallReady StoreFrame WriteReadyView
variable {alignment : Nat} {pub : Nat → Prop} {va : BitVec 64} {s : State} {n : Nat}

open ScalarStore (Facts)

theorem starting (x : Op) (h : Facts pub va n s alignment) : Facts pub va n (start x s) alignment := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := startRegs x s
  have m : (start x s).mem = viewed.mem := by unfold start before seen; simp only [skipState_mem, viewed]
  have a : LdpScope pub 0 viewed := ldpScope_see _ h.scope
  have b : DataMemoryBacked viewed := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs r m
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.size, h.align⟩

theorem write (size : n = 8 ∨ n = 16) (h : Facts pub va n s alignment) (tag : Bool) (D : AccessDescriptor) :
    WriteReady s va (IsaWitness.Forms.Impl.Mem.accGPR0 .MemOp_STORE false false tag D s.regs)
      n true false := by
  obtain ⟨c,I⟩ := inScope_of_ldpScope h.scope D
  have S := IsaWitness.Release.Export.WriteReadyView.accScope_accGPR0 tag D s.regs h.scope.2.1.1 h.scope.2.1.2
  refine writeReady_normal h.backed h.scope.1.memPrem (dataStoreAcc_accGPR0 tag D s.regs) S
    (machineScope_of_inScope I h.scope.1.el20 rfl rfl) ?_ h.normal rfl
    (by omega) (by simp; exact size) h.low
  intro i hi
  obtain ⟨_,_,e,_⟩ := h.dest i hi
  rw [e]
  rfl

theorem ready {x : Op} (size : len x = 8 ∨ len x = 16)
    (h : Facts pub (addr x s) (len x) s (len x / 2)) (a : IsaWitness.Release.TwoRun.ScalarIndex.Ready x s) : Ready x s := by
  have lse := h.scope.1.memPrem.lse2
  refine ⟨a,?_,h.align,size,?_⟩
  · unfold seen
    rw [IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
    exact lse
  intro D
  have w := write size (starting x h) (tc x) D
  rw [show (start x s).regs = (seen x s).regs from IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _] at w
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.PairIndex
end
