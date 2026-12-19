/- SPDX-License-Identifier: Apache-2.0 -/
module
public import CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push.HeapPush
public import CertiFFI.Card.Rules.Release.Export.SeeResetView
/-!
# `Release.TwoRun.CalleeSummary.Push.Post`: push's fast path meets `PushedX` (D2309 C1)

`pushedX_at`: from the trace invariant at the entry (`Inv e s 0 s`) and at the return
(`Inv e s 19 t`), `PushedX s t`. A low entry reading mirrors the entry view (`Inv.view`), so
`pushed_core` applies; at the return the view is `Ent.mAt m` on the heap's bytes
(`viewAt19_mAt`), the GPRs are `gAt 19`, and the heap's regions are unchanged (so still low).
-/
@[expose] public section
namespace CertiFFI.Programs.Signer.Function.Evidence.Release.TwoRun.CalleeSummary.Push
open CertiFFI.Card.Rules.Release.TwoRun
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary
open CertiFFI.Card.Rules.Std.Cycle
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
open CertiFFI.Card.Rules.Release.TwoRun.CalleeSummary.Rep
open CertiFFI.Programs.Signer.Function.Evidence.Release.Export.CalleeSummary.Push (Entry BHeap BCell bytesOf PushedX byte)
set_option autoImplicit false

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The pushed byte is `W1`'s low byte. -/
theorem le_byte (g : BitVec 64) : Ent.le g 0 = g.truncate 8 := by
  apply BitVec.eq_of_toNat_eq
  simp [Ent.le, BitVec.extractLsb'_toNat]

/-- **Push's fast path meets `PushedX`.** -/
theorem pushedX_at (e : Ent) (hok : e.Ok) {s t : State} (h0 : Inv e s 0 s)
    (h19 : Inv e s 19 t) : PushedX s t := by
  intro heap target rest owner tail value m hlow hmir he hx
  have hg0 : s.regs.gpr = e.g0 := h0.gpr
  have hsp : s.regs.SP_EL0 = e.sp := by rw [h0.sp]; simp [Ent.spAt]
  have he' : Entry heap target rest owner tail value (Mach.mk m e.g0) e.sp := by
    have := he; unfold machOf at this; rwa [hg0, hsp] at this
  have hmV : ∀ x, bytesOf heap.geometry x → e.V x = some (m x) := by
    intro x hx'
    have hv := h0.view x (hlow x hx')
    rw [CertiFFI.Card.Rules.Release.Export.SeeResetView.el0ReadByte?_seeReset, hmir x hx'] at hv
    exact hv.symm
  obtain ⟨heap', cell, hc, hp, hr, rel, cm, cbase, cphase, cba, cex, hrest, htail⟩ :=
    pushed_core e hok heap target rest owner tail value m hmV he' hx
  have hF : bytesOf heap'.geometry = bytesOf heap.geometry := by
    funext x; simp only [bytesOf, hc, hp, hr]
  refine ⟨heap', cell, e.mAt m, ?_, ?_, ?_, cm, ?_, ?_, cba, cex, hrest, htail⟩
  · rw [hF]; exact hlow
  · rw [hF]
    intro x hx'
    rw [← CertiFFI.Card.Rules.Release.Export.SeeResetView.el0ReadByte?_seeReset, h19.view x (hlow x hx')]
    exact e.viewAt19_mAt hok (fun _ => hmV x hx')
  · unfold machOf; rw [h19.gpr]; exact rel
  · rw [h19.gpr, e.g19_0, cbase]
  · rw [cphase, le_byte, byte, hg0]
