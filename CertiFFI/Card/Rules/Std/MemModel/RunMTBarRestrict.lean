/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Export.InstructionData.CatEmbed
public import IsaWitness.Std.MemModel.Export.InstructionFacts.CatEmbed
public import CertiFFI.Card.Rules.Std.MemModel.Interface.RunMTBar
open IsaWitness.Std.MemModel.Conformance (HwRunTrace)
public section
/-!
# Dropping barrier events (Lane CO, O-RunBarriers; burn-5 r4 recommendation (a))

`restrict`: a realisation over `RunEvB R bars` (byte events and barrier events) that is
`Cat.Consistent` and satisfies `BlocksAtAtomicMTB` restricts, along `RunEvB.mem`, to a realisation
over `RunEv R` that is `RealizesRunMT`, `Cat.Consistent` and `BlocksAtAtomicMT`. So the barrier
form of the C2 premise implies the memory-only form, and consumers carry ONE conformance premise.
The proof is `CatEmbed.consistent_pull`: barrier events are not memory or register-write events
and are not `lxsx` sources.
-/

namespace CertiFFI.Card.Rules.Std.MemModel.Conformance
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Conformance
set_option autoImplicit false
open CatEmbed

variable {v : Variant} {R : HwRunTrace} {thr : Nat → Nat} {bars : Nat → List BarrierKind}
  {ex : CandidateExec (RunEvB R bars)}

/-- `RunEvB.mem` embeds the byte events: barrier events are neither memory accesses nor register
writes nor `lxsx` sources. -/
theorem memEmbedding (hr : RealizesRunMTBar v R thr bars ex) :
    Embedding (RunEvB.mem : RunEv R → RunEvB R bars) ex where
  inj := fun _ _ h => RunEvB.mem.inj h
  cover := by
    intro e
    rcases e with a | ⟨i, k⟩
    · exact .inl ⟨a, rfl⟩
    · refine .inr ⟨?_, ?_, ?_, ?_⟩
      · simp [CandidateExec.W, CandidateExec.setOf, hr.2.1, runBaseEvB, Event.isW]
      · simp [CandidateExec.R, CandidateExec.setOf, hr.2.1, runBaseEvB, Event.isR]
      · simp [CandidateExec.Wreg, CandidateExec.setOf, hr.2.1, runBaseEvB, Event.isWreg]
      · intro x h
        rw [hr.2.2.2.2.2.1] at h
        cases x <;> exact h

/-- **Restriction to byte events.** -/
theorem restrict (hr : RealizesRunMTBar v R thr bars ex) (hc : Cat.Consistent v ex)
    (hb : BlocksAtAtomicMTB v R bars ex) :
    RealizesRunMT v R thr (pull ex RunEvB.mem) ∧ Cat.Consistent v (pull ex RunEvB.mem) ∧
      BlocksAtAtomicMT v R (pull ex RunEvB.mem) := by
  obtain ⟨hbc, hev, hpo, hrmw, hamo, hlx, hsm, hd, hcl, ho, hval, htot, htid, hwf⟩ := hr
  have hE := memEmbedding (v := v) (thr := thr) ⟨hbc, hev, hpo, hrmw, hamo, hlx, hsm, hd, hcl, ho,
    hval, htot, htid, hwf⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w r h => hval _ _ h, ?_, fun a b h => htid _ _ h,
    ?_⟩, consistent_pull hE hwf hc, ?_⟩
  · funext a; show ex.ev (.mem a) = _; rw [hev]; rfl
  · funext a b; show ex.po (.mem a) (.mem b) = _; rw [hpo]; rfl
  · funext a b; show ex.rmw (.mem a) (.mem b) = _; rw [hrmw]; rfl
  · funext a b; show ex.amo (.mem a) (.mem b) = _; rw [hamo]; rfl
  · funext a b; show ex.lxsx (.mem a) (.mem b) = _; rw [hlx]; rfl
  · funext a b; show ex.sm (.mem a) (.mem b) = _; rw [hsm]; rfl
  · funext a b; show ex.iicoData (.mem a) (.mem b) = _; rw [hd]; rfl
  · funext a b; show ex.iicoCtrl (.mem a) (.mem b) = _; rw [hcl]; rfl
  · funext a b; show ex.iicoOrder (.mem a) (.mem b) = _; rw [ho]; rfl
  · intro r hR
    obtain ⟨w, hw⟩ := htot _ hR
    obtain ⟨w', rfl⟩ := image_of_W hE (hwf.rf_type _ _ hw).1
    exact ⟨w', hw⟩
  · exact
      { rf_type := fun w r h => hwf.rf_type _ _ h
        rf_func := fun w1 w2 r h1 h2 => RunEvB.mem.inj (hwf.rf_func _ _ _ h1 h2)
        co_loc := fun a b h => hwf.co_loc _ _ h
        co_irrefl := fun a h => hwf.co_irrefl _ h
        co_trans := fun a b c h1 h2 => hwf.co_trans _ _ _ h1 h2
        co_total_same_loc := fun a b ha hb hl hne =>
          hwf.co_total_same_loc _ _ ha hb hl fun h => hne (RunEvB.mem.inj h)
        rmw_type := fun r w h => hwf.rmw_type _ _ h }
  · have hab : Fwd RunEvB.mem (atomicBoundaryOrderMT R) (atomicBoundaryOrderMTB R bars) := by
      show ∀ _ _, _
      intro a b h
      cases a with
      | init _ => exact h.elim
      | step i1 e1 =>
        cases b with
        | init _ => exact h.elim
        | step i2 e2 => exact ⟨i1.val, i2.val, rfl, rfl, h.1, h.2⟩
    have hF := fwd_plus (fwd_union (ob_fwd (v := v) hE) hab)
    unfold Fwd at hF
    exact fun a h => hb (.mem a) (hF a a h)

end CertiFFI.Card.Rules.Std.MemModel.Conformance
