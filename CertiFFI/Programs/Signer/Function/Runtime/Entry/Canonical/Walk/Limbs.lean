/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.Entry.Canonical.Walk.Pack

@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
open CertiFFI.Programs.Signer.Runtime.SealWitness.Path
open CertiFFI.Programs.Signer.Function.Evidence.Release.Function.IsCanonical
open CertiFFI.Card.Rules.Release.Export
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.ModelIface.Model
open IsaWitness.Forms.Impl
open OSWitness.Contract OSWitness.Linux OSWitness.Machine
open CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Step (el0ReadByte_seeReset)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local instance] SveV1Closed.modelFacts_ForArch SveV1Closed.step_StepFacts
attribute [local instance] SveV1Closed.arch_ArchFacts_Translate_PropsWalk

open KitL1
variable {C : Context} {s : State} {e : Main.Ent}

theorem pack21 (h : Saving C e 19 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 20 t := by
  have cur : C.At 21 s := h.cur
  have hw : Continues (word 21) := ⟨hav_21,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x21
    (by decide +kernel) enc_21 (by decide)
  refine h.reg (by decide) hw static_22 r ?_ rfl rfl
  rw [orrValue,gprVec_projRegs,h.g]
  change (e.gAt 19).setIfInBounds 20 ((e.gAt 19)[8] ||| ((e.gAt 19)[9] <<< 32)) = _
  rw [e.g19_8,e.g19_9]
  rfl

theorem pack22 (h : Saving C e 20 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 21 t := by
  have cur : C.At 22 s := h.cur
  have hw : Continues (word 22) := ⟨hav_22,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x22
    (by decide +kernel) enc_22 (by decide)
  refine h.reg (by decide) hw static_23 r ?_ rfl rfl
  rw [orrValue,gprVec_projRegs,h.g]
  change (e.gAt 20).setIfInBounds 21 ((e.gAt 20)[10] ||| ((e.gAt 20)[11] <<< 32)) = _
  rw [e.g20_10,e.g20_11]
  rfl

theorem pack23 (h : Saving C e 21 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 22 t := by
  have cur : C.At 23 s := h.cur
  have hw : Continues (word 23) := ⟨hav_23,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x23
    (by decide +kernel) enc_23 (by decide)
  refine h.reg (by decide) hw static_24 r ?_ rfl rfl
  rw [orrValue,gprVec_projRegs,h.g]
  change (e.gAt 21).setIfInBounds 22 ((e.gAt 21)[12] ||| ((e.gAt 21)[13] <<< 32)) = _
  rw [e.g21_12,e.g21_13]
  rfl

theorem pack24 (h : Saving C e 22 s) :
    ∃ t, C.Read 1 s t ∧ Saving C e 23 t := by
  have cur : C.At 24 s := h.cur
  have hw : Continues (word 24) := ⟨hav_24,by decide⟩
  obtain ⟨t,_,_,r⟩ := orr cur.ready (cur.guard hw (by decide +kernel)) x24
    (by decide +kernel) enc_24 (by decide)
  refine h.reg (by decide) hw static_25 r ?_ rfl rfl
  rw [orrValue,gprVec_projRegs,h.g]
  change (e.gAt 22).setIfInBounds 23 ((e.gAt 22)[14] ||| ((e.gAt 22)[15] <<< 32)) = _
  rw [e.g22_14,e.g22_15]
  rfl

theorem packArgs (h : Saving C e 17 s) :
    ∃ t, C.Read 6 s t ∧ Marked C (Saving C e) 17 23 s t [13,14,15,16] ∧ Saving C e 23 t := by
  obtain ⟨_,a,h18⟩ := fp19 h
  obtain ⟨_,b,h19⟩ := request20 h18
  obtain ⟨_,c,h20⟩ := pack21 h19
  obtain ⟨_,d,h21⟩ := pack22 h20
  obtain ⟨_,f,h22⟩ := pack23 h21
  obtain ⟨_,g,h23⟩ := pack24 h22
  exact ⟨_,((((a.append b).append c).append d).append f).append g,
    Marked.one (stores := [13,14,15,16]) (I := Saving C e) (i := 17) a h |>.push b h18 |>.push c h19
      |>.push d h20 |>.push f h21 |>.push g h22,h23⟩

end CertiFFI.Programs.Signer.Runtime.EntryCard.Canonical.Walk
end
