/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Runtime.EntryCard.Interrupted.CtSign.Mask.Step

/-! A faster check for one word. Each of the 786 instruction forms is judged once; a word then only has
to miss the few suspect forms. -/

open IsaWitness.Release.Export.Walk (candidates pathCalls)
@[expose] public noncomputable section
namespace CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.ModelIface.Model
open IsaWitness.Release.Export.FormInventory (fullInventory)
open CertiFFI.Card.Rules.Release.Export CertiFFI.Card.Rules.Release.Export.SvebM1b
open CertiFFI.Card.Walk
open CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.PageOne (iAvoid)
open IsaWitness.Forms.Export.SeeClean (seeRaiserForms18)
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

/-- The form writes nothing of the list and calls only what a run has. -/
def formOk (f : Form) : Bool :=
  match fullInventory f with
  | none => true
  | some W => (W.effects.writes.all fun x => iAvoid.all fun l => l == .pstate .EL || !x.overlaps l) &&
      W.effects.calls.all fun k => decide (k ∈ pathCalls)

/-- The word matches no suspect form and is no re-decoding word. -/
def quick (suspects : List Form) (w : BitVec 32) : Bool :=
  (suspects.all fun f => !matchesForm f w) &&
    ((seeRaiserForms18.all fun f => !matchesForm f w) || IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w)

theorem nonRaiser_of_miss {w : BitVec 32} (h : (seeRaiserForms18.all fun f => !matchesForm f w) = true) :
    IsaWitness.Release.Export.CardNoRetry.NonRaiserWord w = true := by
  unfold IsaWitness.Release.Export.CardNoRetry.NonRaiserWord
  cases e : classifyForm w with
  | none => rfl
  | some f =>
    have hit : matchesForm f w = true := by simpa using List.find?_some e
    simp only [Option.all_some, decide_eq_true_eq]
    intro mem
    have miss := List.all_eq_true.mp h f mem
    rw [hit] at miss; cases miss

theorem quick_ordinary {suspects : List Form} {w : BitVec 32}
    (forms : (allForms.all fun f => formOk f || decide (f ∈ suspects)) = true)
    (ok : quick suspects w = true) : ordinary w = true := by
  simp only [quick, Bool.and_eq_true] at ok
  have each : ∀ f ∈ candidates w, formOk f = true := by
    intro f hf
    obtain ⟨mem, hit⟩ := List.mem_filter.mp hf
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp forms f mem) with h | h
    · exact h
    · have miss := List.all_eq_true.mp ok.1 f (of_decide_eq_true h)
      rw [hit] at miss; cases miss
  simp only [ordinary, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, (Bool.or_eq_true_iff.mp ok.2).elim nonRaiser_of_miss id⟩
  · refine List.all_eq_true.mpr fun f hf => ?_
    have h := each f hf
    unfold formOk at h
    split at h
    · next e => rw [e]
    · next e => rw [e]; exact (Bool.and_eq_true_iff.mp h).1
  · refine List.all_eq_true.mpr fun f hf => ?_
    have h := each f hf
    unfold formOk at h
    split at h
    · next e => rw [e]
    · next e => rw [e]; exact (Bool.and_eq_true_iff.mp h).2

end CertiFFI.Programs.Signer.Runtime.EntryCard.Interrupted.CtSign.Mask
