/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZeroPayload
public import CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0LeafSchedule

/-! Supply normalization at the generated call and certify the complete invocation. -/
@[expose] public noncomputable section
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
attribute [local instance] SveV1Closed.step_StepFacts SveV1Closed.modelFacts_ForArch
attribute [local instance] SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] SveV1Closed.modelFacts_Model_LocFrame_Restore

open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region CertiFFI.Card.Walk.OpStep
open CertiFFI.Card.Rules.Std.Cycle CertiFFI.Card.Walk.CT0Step
open CertiFFI.Card.Walk.RegionRelLoop CertiFFI.Card.Walk.TwoRunTable
open CtFeIsZeroBlocks CT0Linked CT0CallTiming

open CT0Plan CT0LabelPlan CtFeIsZeroRoute
open CtFeIsZero (listing)
attribute [local instance] SveV1Closed.missingSysValid IsaWitness.Release.Export.FormInventory.formsOpen

variable {c : Context} {E : Env} {sp : BitVec 64}

abbrev enterNorm (E : Env) (c : Context) (sp : BitVec 64) :=
  labels.after listing (boundary E c sp) 8 8 9

abbrev resume (E : Env) (c : Context) (sp : BitVec 64) :=
  labels.point (boundary E c sp) 36 9

private theorem pub {f g : Nat → Bool}
    (h : ∀ i : Fin 31, f i.val = true → g i.val = true) :
    ∀ l ∈ kernelPub g, l ∈ kernelPub f := by
  intro l hl
  obtain ⟨hm,hk⟩ := List.mem_filter.mp hl
  refine List.mem_filter.mpr ⟨hm,?_⟩
  cases l with
  | gpr i =>
    simp only [kernelKeep,Bool.not_eq_true'] at hk ⊢
    cases e : f i.val with
    | false => rfl
    | true => exact absurd (h i e) (by rw [hk]; decide)
  | _ => rfl

private theorem enterMask : ∀ i : Fin 31,
    CT0LabelPlan.mask (labels.childMask 8) i.val = true → CT0FeNorm.mask i.val = true := by
  decide +kernel

private theorem exitMask : ∀ i : Fin 31,
    CT0FeNorm.mask i.val = true → CT0LabelPlan.mask (labels.pubAt 9) i.val = true := by
  decide +kernel

variable (x : Site E (c.base listing) c.ret)
    (word : CT0Bl.word x.bl.imm = CtFeIsZero.words 8)
    (events : CT0Decode.Events)

include x word in
theorem normInput (s : State) (h : reached (invocation E c sp) 9 s) :
    Child E (c.base listing) c s := by
  obtain ⟨_,hu,r⟩ := h
  exact hu.1.child x (callerBL x word) r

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

theorem adapt : Transport (c.child listing 8) (enterNorm E c sp) (resume E c sp)
    (normBody x word events sp).lock := by
  refine ⟨by rw [(normTime x word events (sp := sp)).1]; decide,?_,?_⟩
  · intro s t h
    refine ⟨⟨fun l hl => h.1.regs l (pub enterMask l hl),h.1.choice,h.1.occ,h.1.mem,
      trivial,trivial⟩,?_⟩
    change reached (reached (invocation E c sp) 9) 0 s ∧ reached (reached (invocation E c sp) 9) 0 t
    rw [reached_zero]
    have hst : boundary E c sp 9 s ∧ boundary E c sp 9 t := h.2
    exact ⟨hst.1.1,hst.2.1⟩
  intro s t _ _ h
  refine ⟨⟨fun l hl => h.1.regs l (pub exitMask l hl),h.1.choice,h.1.occ,h.1.mem,
    trivial,trivial⟩,?_⟩
  have ht : reached (reached (invocation E c sp) 9) 27 s ∧
      reached (reached (invocation E c sp) 9) 27 t := h.2
  rw [reached_add] at ht
  exact ⟨holds x ht.1,holds x ht.2⟩

variable (hc : c.base = Shared.base)

def normalization (sp : BitVec 64) (placed : c.base = Shared.base) :
    CT0LabelPlan.Child c listing 8 CtFeNorm.listing (enterNorm E c sp) (resume E c sp) 27 where
  entry := by
    intro s hs
    have pc := (normInput x word s (sp := sp) (afterHolds hs).1).init.1.1
    have same : c.base CtFeNorm.listing = c.base listing := by
      rw [placed]
      decide +kernel
    rw [Context.pc,ite_eq_right (by decide : 0 ≠ CtFeNorm.listing.count)]
    change s.regs._PC = CtFeNormBlocks.pcAt (c.base CtFeNorm.listing) 0
    rw [same]
    exact pc
  exitPC := by
    intro s hs
    have hr : reached (invocation E c sp) 36 s := hs.1
    obtain ⟨_,hu,r⟩ := hr
    obtain ⟨d,st,ok,_⟩ := hu.1.trace
    obtain ⟨_,cur,_⟩ := x.snapshot d (by decide : 9 < 19) ok hu.1.atPC st r
    exact cur.ready.atPC
  run := CT0Assembly.ofCaller (normBody x word events sp) (by exact List.mem_singleton.mpr rfl)
    (adapt x word events) (normTime x word events).2 (normTime x word events).1

def inputs (sp : BitVec 64) : Data labels (path c) (payload E c sp) where
  events := events
  dest := destination x
  visit _ _ _ _ := visit x word
  child a k y n v call := by
    obtain ⟨_,rfl,rfl,info⟩ := position v
    obtain ⟨rfl,rfl⟩ := info call
    exact normalization x word events sp hc

def atSharedBase (sp : BitVec 64) :
    CT0Assembly.Certified c listing (labels.point (boundary E c sp) 0 0)
      (labels.point (boundary E c sp) 46 CtFeIsZero.count) 46 :=
  CtFeIsZeroRoute.atBase c hc (inputs x word events hc sp)

end CertiFFI.Programs.Signer.Function.Card.CTKernel.CT0FeIsZero
end
