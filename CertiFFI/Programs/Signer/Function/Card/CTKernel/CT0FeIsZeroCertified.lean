/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroPayload
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafSchedule

/-! Supply normalization at the generated call and certify the complete invocation. -/
@[expose] public noncomputable section
attribute [local instance] CertiFFI.Programs.Signer.Function.Card.CTKernel.Load.signed
namespace CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Leak
open IsaWitness.Release.TwoRun
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Walk.Listing
open CertiFFI.Programs.Signer.Function.CTKernel.Gen
open CT0Route CT0KernelEnv CT0ScIsZero CT0Caller
open IsaWitness.Forms.Impl.Forms.LoadStore
set_option autoImplicit false
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_StepFacts IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

open CT0Plan CT0LabelPlan CtFeIsZeroRoute
open CtFeIsZero (listing)
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen

variable {c : Context} {E : Env} {sp : BitVec 64}

variable (x : Site E (c.base listing) c.ret)
    (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8)
    (events : CT0Decode.Events)

include x word in
theorem normInput (s : State) (h : reached (invocation E c sp) 9 s) :
    Child E (c.base listing) c s := by
  obtain ⟨_,hu,r⟩ := h
  exact hu.1.child x (callerBL x word) (callerGo x word) r

variable [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts]

def normBody (sp : BitVec 64) :=
  CT0FeNorm.leaf.ofSubset CT0FeNorm.checked CT0FeNorm.safe CtFeNorm.ct1_spec
    events.pair c.sec c.r0 E (CtFeNormBlocks.pcAt (c.base listing))
    (CT0FeNorm.Start E (c.base listing) (pcAt (c.base listing) 9))
    (CT0FeNorm.progress x.good x.det x.norm (x.code.1 9 (by decide)))
    (CT0FeNorm.views x.good x.det x.norm) (reached (invocation E c sp) 9) (normInput x word)

theorem normTime : (normBody x word events sp).lock.steps = 27 ∧
    Visible (normBody x word events sp).lock := by
  unfold normBody CT0PairLeaf.Shape.ofSubset CT0PairLeaf.Shape.cert CT0FnCert.straightLeaf
  apply scheduleOfSingleSteps
  · exact fun _ _ => kernelPub_pc CT0FeNorm.mask
  exact fun _ _ => rfl

theorem adapt : Transport (c.child listing 8)
    (labels.after listing (reached (invocation E c sp)) 8 8 9)
    (labels.point (reached (invocation E c sp)) 36 9) (normBody x word events sp).lock := by
  apply childTransport
  · rw [(normTime x word events (sp := sp)).1]; decide
  · change ∀ i : Fin 31, CT0LabelPlan.mask (labels.childMask 8) i.val = true →
      CT0FeNorm.mask i.val = true
    decide +kernel
  · change ∀ i : Fin 31, CT0FeNorm.mask i.val = true →
      CT0LabelPlan.mask (labels.pubAt 9) i.val = true
    decide +kernel
  · rw [reached_zero]; exact fun _ h => h
  · rw [reached_add]; exact fun _ h => h

variable (hc : c.base = Shared.base)

def inputs (sp : BitVec 64) : Data labels (path c) (payload E c sp) := by
  refine single.data (holds x) (duration c) events (done x) (fun _ _ _ _ => visit x word) ?_
  intro a y n v
  obtain ⟨_,rfl,rfl,info⟩ := position v
  obtain ⟨_,rfl⟩ := info (by decide +kernel)
  refine childAt (CT0Assembly.ofCaller (normBody x word events sp) (List.mem_singleton.mpr rfl)
    (adapt x word events) (normTime x word events).2 (normTime x word events).1) ?_ ?_
  · intro s hs
    have pc := (normInput x word s (sp := sp) hs).init.1.1
    have same : c.base CtFeNorm.listing = c.base listing := by rw [hc]; decide +kernel
    change s.regs._PC = CtFeNormBlocks.pcAt (c.base CtFeNorm.listing) 0
    rw [same]; exact pc
  · rintro s ⟨_,hu,r⟩
    obtain ⟨d,st,ok,_⟩ := hu.1.trace
    exact (x.snapshot d (by decide : 9 < 19) ok hu.1.atPC st r).2.1.ready.atPC

def atSharedBase (sp : BitVec 64) :
    CT0Assembly.Certified c listing (labels.point (boundary E c sp) 0 0)
      (labels.point (boundary E c sp) 46 CtFeIsZero.count) 46 :=
  CtFeIsZeroRoute.atBase c hc (inputs x word events hc sp)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
