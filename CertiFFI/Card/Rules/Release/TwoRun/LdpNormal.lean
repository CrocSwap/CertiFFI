/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunLdpNormal
public import CertiFFI.Card.Rules.Release.TwoRun.LdpExactFacts

/-! Normal-memory paired loads at arbitrary byte offsets. -/
open IsaWitness.Release.TwoRun.LdpExact (FactsAt NormalFacts)
open IsaWitness.Release.Export.ReadReadyView (inScope_of_view readAt_of_view translate_unaligned_eq)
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

def NormalEvents : Prop := PairEvents (fun pub va _ => NormalFacts pub va)

variable {pub : Nat → Prop} {va anchor : BitVec 64} {s t : State}

theorem FactsAt.same (h : FactsAt pub anchor va s) (hr : t.regs = s.regs) (hm : t.mem = s.mem) :
    FactsAt pub anchor va t := by
  have v := ViewKeep.viewKeep_sameRegs hr hm
  refine ⟨ldpScope_regs_mem hr hm h.scope,IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_sameRegs hr hm
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,?_,fun i hi => v.leaf _ (h.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact h.bytes i hi

theorem FactsAt.updated (h : FactsAt pub anchor va s)
    {addr : BitVec 64} {c : Cfg} {acc : Access} {alt : Alt}
    (hc : cfgAt s addr = some c) (hw : acc.write = false)
    (ha : alt ∈ (translate c (memOf s) acc addr).alts) :
    FactsAt pub anchor va {s with mem := applyUpdate c.ee s.mem alt.update} := by
  have v := ViewKeep.viewKeep_leafUpdate hc ha h.sep
  refine ⟨ldpScope_applyUpdate hc hw ha h.scope,IsaWitness.Release.TwoRun.DataBackedFrame.dataMemoryBacked_leafUpdate hc ha
    (IsaWitness.Release.TwoRun.LdpReadFacts.bigEndPre_of_userCtx h.scope.1.abortReady.phase.1.user) h.backed,
    v.sep h.sep,h.low,?_,fun i hi => v.leaf _ (h.normal i hi)⟩
  intro i hi
  rw [v.readByte]
  exact h.bytes i hi

end CertiFFI.Card.Rules.Release.TwoRun.LdpExact
end
