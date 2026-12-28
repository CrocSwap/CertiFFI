/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLdpExactFacts
public import CertiFFI.Card.Rules.Release.Export.ReadReadyViewTc
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExact
public import CertiFFI.Card.Rules.Release.TwoRun.LdpReadFacts

/-! Sufficient machine and translation facts for a paired read through SP or a GPR. -/
open IsaWitness.Release.Export.KitLdpExact (enter_eq)
open IsaWitness.Release.Export.KitTwoRunStep (skipState_mem)
open IsaWitness.Release.TwoRun.LdpExact (FactsAt FactsAtN Op Ready addr len seen start)
open IsaWitness.Release.TwoRun.LdpHcallReady (dataMemoryBacked_seeSet)
open IsaWitness.Release.Export.ReadReadyView (readReady_of_view unalignedReadOk_of_normal)
@[expose] public noncomputable section
namespace CertiFFI.Card.Rules.Release.TwoRun.LdpExact
open IsaWitness.Release.TwoRun IsaWitness.Release.TwoRun.LdpScope
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.Translate
open IsaWitness.Std.Mem.Store IsaWitness.Std.Leak IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.TwoRun IsaWitness.Forms.Impl
open CertiFFI.Card.Rules.Release.Export IsaWitness.Release.Export.KitLdpExact IsaWitness.Release.Export.KitTwoRunStep

open CertiFFI.Card.Rules.Std.Cycle IsaWitness.Std.Cycle
open IsaWitness.Release.Export.ReadReadyView (NormalLeaf)
open LdpHcallReady IsaWitness.Release.Export.ReadReadyView ReadReadyViewTc
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads

abbrev Facts (pub : Nat → Prop) (va : BitVec 64) := FactsAt pub va va

variable {n : Nat} {anchor : BitVec 64} {pub : Nat → Prop} {va : BitVec 64} {s : State}

theorem FactsAtN.starting (x : Op) (h : FactsAtN n pub anchor va s) : FactsAtN n pub anchor va (start x s) := by
  have r : (start x s).regs = (seen x s).regs := by
    unfold start
    rw [enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  have m : (start x s).mem = (seen x s).mem := by
    unfold start
    rw [enter_eq,skipState_mem]
  have a : LdpScope pub anchor (seen x s) := ldpScope_see _ h.scope
  have b : DataMemoryBacked (seen x s) := dataMemoryBacked_seeSet _ h.backed
  have v := ViewKeep.viewKeep_seeSet s x.form.seeIndex
  have w := ViewKeep.viewKeep_sameRegs r m
  refine ⟨ldpScope_regs_mem r m a, IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs r m
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx a.1.abortReady.phase.1.user) b,
    w.sep (v.sep h.sep), h.low, ?_, fun i hi => w.leaf _ (v.leaf _ (h.normal i hi))⟩
  intro i hi
  rw [w.readByte,seen,v.readByte]
  exact h.bytes i hi

theorem FactsAtN.ready {x : Op} (h : FactsAtN (len x) pub anchor (addr x s) s)
    (user : UserReady x.form s) (off : Debug.Off s) (bti : btiFault (seen x s) = false)
    (sp : x.rn.toNat = 31 → IsaWitness.Forms.Impl.LdstKit.spBad (seen x s).regs = false) :
    Ready x s := by
  refine ⟨user,off,bti,sp,h.scope.1.memPrem.lse2,?_⟩
  intro D
  have w := (FactsAtN.starting x h).read x.size x.tag D
  have eq : (start x s).regs = (seen x s).regs := by
    unfold start
    rw [enter_eq,IsaWitness.Release.Export.KitTwoRunStep.skipState_regs]
  rw [eq] at w
  exact w

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact
end
