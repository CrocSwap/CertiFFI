/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunScalarLoadFacts
public import CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a 64-bit unsigned-offset load. -/
open IsaWitness.Release.Export.KitTwoRunStep (skipState_mem)
open IsaWitness.Release.TwoRun.ScalarLoad (Facts Op Ready addr n seen start)
open IsaWitness.Release.Export.ReadReadyView (readAt_of_view)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitStore IsaWitness.Release.Export.KitStoreExact IsaWitness.Release.Export.KitTwoRunStep
open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.Export.ReadReadyView
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

variable {pub : Nat → Prop} {va : BitVec 64} {s t : State}

theorem Facts.starting (x : Op) (h : Facts pub va s) : Facts pub va (start x s) := by
  let viewed := {s with regs := Register.SEE.set x.form.seeIndex s.regs}
  have r : (start x s).regs = viewed.regs := IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _
  have m : (start x s).mem = viewed.mem := skipState_mem _ _
  have a : LdpScope pub va viewed := ldpScope_see _ h.scope
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  refine ⟨ldpScope_regs_mem r m a,?_⟩
  rw [w.readByte,v.readByte]
  exact h.read

theorem Facts.ready {x : Op} (h : Facts pub (addr x s) s) (size : n x = 8)
    (user : UserReady x.form s) (off : Debug.Off s) (bti : btiFault (seen x s) = false) :
    Ready x s := by
  refine ⟨user,off,bti,by rw [size]; exact h.scope.2.2.1,by simp [size],?_⟩
  intro D
  have w := (Facts.starting x h).backed D
  rw [show (start x s).regs = (seen x s).regs from IsaWitness.Release.Export.KitTwoRunStep.skipState_regs _ _] at w
  rw [size]
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.ScalarLoad
end
