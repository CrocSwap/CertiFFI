/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Rules.Release.TwoRun.StpPreWord
public import CertiFFI.Card.Rules.Release.TwoRun.StpFacts
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a private pre-indexed store. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.StpPreWord
open StpWord (Facts)
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export KitLdpPost KitStp KitStpExact KitTwoRunStep
open IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady StoreFrame WriteReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {allow : Nat → Prop}
variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

theorem starting (x : Fields) (h : Facts pub va s allow) : Facts pub va (start x s) allow := by
  have r : (start x s).regs = (seen s).regs := KitTwoRunStep.skipState_regs _ _
  have m : (start x s).mem = (seen s).mem := skipState_mem _ _
  have a : LdpScope pub va (seen s) := ldpScope_see _ h.scope
  have b : DataMemoryBacked (seen s) := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  exact ⟨ldpScope_regs_mem r m a, DataBackedFrame.dataMemoryBacked_sameRegs r m
    (LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    (h.dest.regs v.cfg rfl).regs w.cfg m, h.low,
    fun i hi => w.leaf _ (v.leaf _ (h.normal i hi)), h.align⟩

theorem ready {x : Fields} (h : Facts pub (addr x s) s allow)
    (user : UserReady form s) (off : Debug.Off s) (bti : btiFault (seen s) = false) :
    Ready x s := by
  refine ⟨user,off,bti,h.scope.1.memPrem.lse2,h.align,?_⟩
  intro D
  have w := (starting x h).write (tc x) D
  rw [show (start x s).regs = (seen s).regs from KitTwoRunStep.skipState_regs _ _] at w
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.StpPreWord
end
