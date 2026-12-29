/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Card.Entry.CallSafety.SimdMoves
public import CertiFFI.Card.Entry.CallSafety.StepArith
public import CertiFFI.Card.Entry.CallSafety.StepBits
public import CertiFFI.Card.Entry.CallSafety.StepCompare
public import CertiFFI.Card.Entry.CallSafety.StepElement
public import CertiFFI.Card.Entry.CallSafety.StepFmov
public import CertiFFI.Card.Entry.CallSafety.StepIndexed
public import CertiFFI.Card.Entry.CallSafety.StepMoved
public import CertiFFI.Card.Entry.CallSafety.StepPermute
public import CertiFFI.Card.Entry.CallSafety.StepShift
public import CertiFFI.Card.Entry.CallSafety.StepVectorRest

/-! The recorded step of vector ADD. The generated files of `paths` get the steps in the ten files `Step...` through this one. -/
@[expose] public noncomputable section
namespace CertiFFI.Card.Walk.Simd
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Walk.Region (Env)
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.ModelIface.Model
open IsaWitness.Std.Simd (KeepsControls vectorRun writeMem)
open IsaWitness.Forms.Impl.Forms.VectorLogical
open Sail ArmFull
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.missingSysValid IsaWitness.Release.Export.SveV1Closed.step_StepFacts
attribute [local instance] IsaWitness.Release.Export.FormInventory.formsOpen
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Facts
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_ForArch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Kit_Memory_Security
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_PropsWalk
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchWord
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecSet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3ExecChain
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3MemHelpers
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Fetch
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Add_PairReads
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopAddr
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFull
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_TopFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_WpDet
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Loop
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Pre
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_AFDB
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Igp
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_S1Top
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Translate_L2_Tail
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchTransport
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Fetch_FetchControl
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.s3V2Top_Leaves
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreAlg
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreCompose
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Exception_RestoreComposeMono
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_EndOfDecode
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Debug_Off_Pmu
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_UserEndFrame
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.modelFacts_Model_LocFrame_Restore
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3Undef
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3ProfileOff
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_S3Interrupt
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.step_S3SyncEnd
attribute [local instance] IsaWitness.Release.Export.SveV1Closed.arch_ArchFacts_Open_Translate_IgpCongr
attribute [local instance] IsaWitness.ModelIface.Step.StepFacts.Arch_ArchFacts_Memory_Internal_StorePair_Facts

open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunSimdSteps (addV addV_value add_program)
variable {s₀ : State} {pc nextPC : BitVec 64} {w nextW : BitVec 32} {E : Env}

/-- For a vector instruction that writes one register. The value is computed
from the snapshot before the write, even when a source is the destination. -/
theorem stepResult (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) {form : Form} (D : FormData form)
    (data : IsaWitness.Forms.Export.Inventory.fullData form = some D)
    (cf : classifyForm w = some form) (f : D.Fields) (enc : D.encode f = w)
    (see : Int) (ks sites : List Nat) (rd : BitVec 5) {n : Nat} (value : Regs → BitVec n)
    (shape : ∀ c ∈ D.cases, IsaWitness.Release.Export.SvebM1b.BtiShape see ks
      (IsaWitness.Forms.Impl.VectorResult.prog sites rd.toFin value) (c.prog Rat f))
    (d : BitVec 128)
    (eq : ∀ s a u, TransferSite s₀ x s a u pc w see → (value u.regs).zeroExtend 128 = d) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x rd d)) := by
  refine memoryTimed good det mem nextMem hw hnext hc nr D data cf f enc _ _ _ shape rfl ?_
  intro s a u site
  have done := site.result (E := E) sites rd value
  have same : withLoad x rd (value u.regs) = withLoad x rd d := by
    unfold withLoad
    rw [eq s a u site, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq]
  rwa [same] at done

/-- SIMD integer ADD, for each legal Q and size. -/
theorem stepAdd (good : E.Safe) (det : OpStep.CodeDet E.code) (mem : E.code pc w) (nextMem : E.code nextPC nextW) (hw : Continues w)
    (nr : IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true) (hnext : pc + 4#64 = nextPC) (hc : KeepsControls w)
    (x : Snap) (f : AddVector.Fields) (cf : classifyForm w = some AddVector.form)
    (enc : AddVector.encode f = w) (valid : (AddVector.geometry f).isSome = true) :
    Timed 1 E pc nextPC (atSnap s₀ x) (atSnap s₀ (withLoad x f.rd (addV x.v f))) := by
  refine stepResult good det mem nextMem hw nr hnext hc x AddVector.data rfl cf f enc
    AddVector.form.seeIndex [] [3915,3916,3917] f.rd (AddVector.result f) ?_ _ ?_
  · rw [← add_program f valid]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨false, rfl⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨true, rfl⟩
    cases hc
  · intro s a u site
    rw [addV_value, site.vec]

end CertiFFI.Card.Walk.Simd

namespace CertiFFI.Card.Entry.CallSafety.SimdRecord
open CertiFFI.Card.Walk CertiFFI.Card.Walk.Region
open IsaWitness.Std IsaWitness.Std.Cycle OSWitness.Machine
open IsaWitness.Forms.Impl.Forms.VectorArithmetic
open IsaWitness.Release.Export.TwoRunSimdSteps (addV)
set_option autoImplicit false

variable {plan : AccessPlan} {E : Env} {scope : VA → Prop} {pc next : VA} {w : BitVec 32} {s : State}

theorem add (f : AddVector.Fields) (h : Site plan E pc next (.plain w)) (x : Simd.Snap)
    (enc : AddVector.encode f = w) (cf : classifyForm w = some AddVector.form)
    (valid : (AddVector.geometry f).isSome = true) :
    Contract plan E scope 1 pc next (Simd.atSnap s x) (Simd.atSnap s (Simd.withLoad x f.rd (addV x.v f))) := by
  obtain ⟨c, n, k⟩ := h.word
  obtain ⟨_, after⟩ := h.after
  have step := Simd.stepAdd (s₀ := s) h.good h.det h.code after c n h.step k x f cf enc valid
  have sh : CertiFFI.Card.Entry.shape (.plain w) = .noData := by
    show (if (classifyForm w).any registerOnly = true then CertiFFI.Card.Entry.Shape.noData else CertiFFI.Card.Entry.Shape.unsupported) = .noData
    rw [cf]
    rfl
  exact noData h.placed h.det h.code c n sh step

end CertiFFI.Card.Entry.CallSafety.SimdRecord
end
